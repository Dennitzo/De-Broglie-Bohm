"""Independent unsplit SBP/DG solver for massive Dirac black-bounce transport.

The spatial generator uses the full R(r)=sqrt(r*r+a*a) potential.  Its
matrix exponential is independent of the main characteristic/Strang code.
Old Schwarzschild programs and their archived results remain unchanged.
"""
from pathlib import Path
import argparse
import hashlib
import json
import time
import numpy as np
from numpy.polynomial.legendre import Legendre
from scipy.integrate import cumulative_simpson
from scipy.interpolate import PchipInterpolator
from scipy.sparse import block_diag,bmat,diags
from scipy.sparse.linalg import expm_multiply
from scipy.special import beta

ROOT=Path(__file__).resolve().parents[1]


def lobatto(degree):
    p=Legendre.basis(degree)
    x=np.r_[-1.,np.real_if_close(p.deriv().roots()).real,1.]
    w=2/(degree*(degree+1)*p(x)**2)
    bary=np.array([1/np.prod(x[i]-np.delete(x,i)) for i in range(len(x))])
    d=np.zeros((len(x),len(x)))
    for i in range(len(x)):
        for j in range(len(x)):
            if i!=j:d[i,j]=bary[j]/bary[i]/(x[i]-x[j])
        d[i,i]=-d[i].sum()
    edge=np.zeros_like(d);edge[0,0]=-1;edge[-1,-1]=1
    assert np.max(abs(np.diag(w)@d+d.T@np.diag(w)-edge))<2e-12
    return x,w,d,bary


class BounceDG:
    def __init__(self,cells,degree=5,edges=None,mu=1.,kappa=1.,M=1.,a=1.):
        self.edges=np.linspace(-62.,46.,cells+1) if edges is None else np.asarray(edges)
        self.cells=len(self.edges)-1
        self.h=np.diff(self.edges)
        self.left,self.right=self.edges[[0,-1]]
        self.degree=degree;self.n=degree+1
        self.mu,self.kappa,self.M,self.a=mu,kappa,M,a
        self.xi,self.w,self.d,self.bary=lobatto(degree)
        centers=(self.edges[:-1]+self.edges[1:])/2
        self.r=centers[:,None]+self.h[:,None]*self.xi[None,:]/2
        self.R=np.sqrt(self.r**2+a*a)
        self.v=np.sqrt(2*M/self.R)
        self.weights=self.h[:,None]*self.w[None,:]/2
        self.dim=self.r.size
        operators=[self.transport(sign-self.v) for sign in (1.,-1.)]
        angular=kappa/self.R.reshape(-1)
        self.operator=bmat([[operators[0],diags(angular-1j*mu)],
                             [diags(-angular-1j*mu),operators[1]]],format='csr')
        self.trace=self.operator.diagonal().sum()

    def transport(self,velocity):
        blocks=[]
        for h,a in zip(self.h,velocity):
            d=2*self.d/h
            blocks.append(-.5*(d*a[None,:]+a[:,None]*d))
        op=block_diag(blocks,format='lil')
        for c in range(self.cells):
            for side,node,normal in ((-1,0,-1),(1,self.n-1,1)):
                row=c*self.n+node;a=velocity[c,node]
                multiplier=-normal*2/(self.h[c]*self.w[node])
                op[row,row]+=-multiplier*a
                upwind=c if a*normal>=0 else c+side
                upnode=node if upwind==c else self.n-1-node
                if 0<=upwind<self.cells:
                    op[row,upwind*self.n+upnode]+=multiplier*a
        return op.tocsr()

    def evolve(self,initial,times):
        result=expm_multiply(self.operator,initial.reshape(-1),start=times[0],
            stop=times[-1],num=len(times),endpoint=True,traceA=self.trace)
        return result.reshape(len(times),2,self.cells,self.n)

    def norm(self,state):return np.sum(abs(state)**2*self.weights,axis=(-1,-2,-3))

    def rates(self,state):
        shape=state.shape[:-3]
        outflow=np.zeros(shape);inflow=np.zeros(shape);jumps=np.zeros(shape)
        for component,sign in enumerate((1.,-1.)):
            a=sign-self.v;u=state[...,component,:,:]
            jumps+=np.sum(abs(a[:-1,-1])*abs(u[...,:-1,-1]-u[...,1:,0])**2,axis=-1)
            for c,n,normal in ((0,0,-1),(-1,-1,1)):
                rate=normal*a[c,n]*abs(u[...,c,n])**2
                if normal*a[c,n]>=0:outflow+=rate
                else:inflow-=rate
        return outflow,jumps,inflow

    def generator_balance(self,state):
        derivative=(self.operator@state.reshape(-1)).reshape(state.shape)
        return float(2*np.real(np.sum(np.conj(state)*derivative*self.weights))+sum(self.rates(state)))

    def sample(self,state,r):
        r=np.asarray(r)
        cells=np.clip(np.searchsorted(self.edges,r,side='right')-1,0,self.cells-1)
        local=2*(r-(self.edges[cells]+self.edges[cells+1])/2)/self.h[cells]
        difference=local[:,None]-self.xi[None,:]
        exact=abs(difference)<1e-13
        weights=self.bary[None,:]/np.where(exact,1.,difference)
        weights/=weights.sum(axis=1,keepdims=True)
        for i in np.flatnonzero(exact.any(axis=1)):weights[i]=exact[i].astype(float)
        return np.sum(state[..., :,cells,:]*weights,axis=-1)


def initial_packet(r,mu=1.):
    z=(r-12)/3
    envelope=np.where(abs(z)<1,np.maximum(1-z*z,0)**4,0)/np.sqrt(3*beta(.5,9))
    p=-2.;E=np.hypot(p,mu)
    chi=np.sqrt([(E+p)/(2*E),(E-p)/(2*E)])
    return chi[:,None,None]*envelope[None,...]*np.exp(1j*p*(r-12))[None,...]


def run_level(cells,times,radii,profile_times,labels,local=False):
    start=time.perf_counter()
    edges=None
    if local:
        pieces=[]
        for left,right,h in [(-62.,-2.3,108/cells),(-2.3,-1.2,18/cells),(-1.2,46.,108/cells)]:
            pieces.append(np.linspace(left,right,int(np.ceil((right-left)/h))+1))
        edges=np.r_[pieces[0],pieces[1][1:],pieces[2][1:]]
    solver=BounceDG(cells,edges=edges)
    state=solver.evolve(initial_packet(solver.r),times)
    norms=solver.norm(state)
    outflow,jumps,inflow=solver.rates(state)
    physical_loss=cumulative_simpson(outflow,x=times,initial=0.)
    jump_loss=cumulative_simpson(jumps,x=times,initial=0.)
    penalty_loss=cumulative_simpson(inflow,x=times,initial=0.)
    profiles=solver.sample(state[np.rint(profile_times/(times[1]-times[0])).astype(int)],radii)
    quantiles=np.empty((len(times),len(labels)))
    phirates=np.empty_like(quantiles);velocities=np.empty_like(quantiles)
    qpath=np.empty_like(quantiles)
    for it in range(len(times)):
        psi=solver.sample(state[it],radii)
        q=np.sum(abs(psi)**2,axis=0)
        cdf=cumulative_simpson(q,x=radii,initial=0.)
        keep=np.r_[True,np.diff(cdf)>1e-15]
        quantiles[it]=PchipInterpolator(cdf[keep],radii[keep])(labels)
        pointpsi=solver.sample(state[it],quantiles[it])
        qp=np.sum(abs(pointpsi)**2,axis=0);qpath[it]=qp
        R=np.sqrt(quantiles[it]**2+1)
        velocities[it]=np.sum((np.array([1.,-1.])[:,None]-np.sqrt(2/R))*abs(pointpsi)**2,axis=0)/qp
        phirates[it]=-2*np.imag(pointpsi[0].conj()*pointpsi[1])/(R*qp)
    angles=cumulative_simpson(phirates,x=times,axis=0,initial=0.)
    dt=times[1]-times[0]
    derivative=(quantiles[:-4]-8*quantiles[1:-3]+8*quantiles[3:-1]-quantiles[4:])/(12*dt)
    guidance_error=abs(derivative-velocities[2:-2])
    R=np.sqrt(quantiles**2+1)
    speed2=(velocities+np.sqrt(2/R))**2+(R*phirates)**2
    record=dict(level=cells,cells=solver.cells,minimum_cell_width=float(min(solver.h)),maximum_cell_width=float(max(solver.h)),
        local_refinement=local,degree=solver.degree,norm_initial=float(norms[0]),norm_final=float(norms[-1]),
        max_norm_drift=float(max(abs(norms-norms[0]))),
        physical_outflow=float(physical_loss[-1]),numerical_jump_loss=float(jump_loss[-1]),
        weak_inflow_penalty=float(penalty_loss[-1]),
        max_integrated_balance=float(max(abs(norms-norms[0]+physical_loss+jump_loss+penalty_loss))),
        max_generator_balance=max(abs(solver.generator_balance(state[i])) for i in range(0,len(times),40)),
        max_guidance_error=float(np.max(guidance_error)),minimum_path_density=float(qpath.min()),
        max_equatorial_speed_squared=float(speed2.max()),
        final_quantiles=quantiles[-1].tolist(),final_angles=angles[-1].tolist(),
        seconds=time.perf_counter()-start)
    arrays=dict(edges=solver.edges,nodes=solver.r,states=state,psi_profiles=profiles,
        norms=norms,outflow_rate=outflow,jump_rate=jumps,inflow_penalty_rate=inflow,
        quantiles=quantiles,velocities=velocities,angular_velocities=phirates,
        azimuthal_angles=angles,path_density=qpath,equatorial_speed_squared=speed2)
    print(json.dumps(record),flush=True)
    return record,arrays


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tag',required=True)
    parser.add_argument('--cells',type=int,nargs='+',default=[360,720])
    parser.add_argument('--end',type=float,default=28.)
    parser.add_argument('--local',action='store_true')
    args=parser.parse_args()
    out=ROOT/'work'/f'nonsing_independent_{args.tag}.json'
    assert not out.exists() and not out.with_suffix('.npz').exists()
    times=np.linspace(0,args.end,round(args.end/.05)+1)
    radii=np.linspace(-62,46,10801)
    profile_times=np.linspace(0,args.end,9)
    labels=np.array([.1,.25,.5,.75,.9])
    arrays=dict(times=times,radii=radii,profile_times=profile_times,labels=labels)
    records=[];previous=None
    for cells in args.cells:
        record,data=run_level(cells,times,radii,profile_times,labels,args.local)
        if previous is not None:
            record['max_previous_profile_L2']=float(np.max(np.sqrt(np.trapezoid(
                np.sum(abs(data['psi_profiles']-previous)**2,axis=1),x=radii,axis=-1))))
        records.append(record);previous=data['psi_profiles']
        arrays.update({f'c{cells}_{key}':value for key,value in data.items()})
    finest=records[-1]
    checks=dict(norm_drift=finest['max_norm_drift']<2e-7,
        negligible_physical_boundary_flux=finest['physical_outflow']<1e-12,
        low_numerical_dissipation=finest['numerical_jump_loss']<2e-7,
        discrete_generator_balance=finest['max_generator_balance']<2e-11,
        integrated_balance=finest['max_integrated_balance']<2e-7,
        radial_guidance=finest['max_guidance_error']<2e-3,
        selected_paths_nonzero=finest['minimum_path_density']>1e-5,
        full_current_causality=finest['max_equatorial_speed_squared']<=1+1e-12,
        profile_refinement=finest.get('max_previous_profile_L2',0)<2e-5)
    np.savez_compressed(out.with_suffix('.npz'),**arrays)
    payload=dict(schema='independent-black-bounce-dirac-v1',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        parameters=dict(M=1,mu=1,a=1,kappa=1,left=-62,right=46,end_time=args.end,
                        p0=-2,center=12,halfwidth=3),
        method='Degree-5 SBP/DG with upwind flux; unsplit sparse matrix exponential',
        records=records,checks={key:bool(value) for key,value in checks.items()},
        all_checks_pass=bool(all(checks.values())),
        arrays_file=out.with_suffix('.npz').relative_to(ROOT).as_posix(),
        arrays_sha256=hashlib.sha256(out.with_suffix('.npz').read_bytes()).hexdigest())
    out.write_text(json.dumps(payload,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(output=str(out),checks=checks,passed=payload['all_checks_pass'])),flush=True)
    assert payload['all_checks_pass'],checks


if __name__=='__main__':main()
