"""Independent two-clock Gaussian calculation using covariance and CDF maps.

This implementation never imports the main calculation, and its numerical
guidance uses explicit real rational coefficients instead of a complex matrix
inverse. Piecewise clock transports use exact conditional Gaussian CDF maps.
The finite model tests state integrability versus configuration integrability;
it is not an implementation of gravitational constraint operators.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import solve_ivp
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "work/found_gaussian_independent_20261018.json"
DATA = ROOT / "inputs/found_gaussian_independent_20261018.npz"


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def covariance(s, t, a=2.0, b=1.0, c=2.0):
    d = a*c-b*b
    if a <= 0 or d <= 0:
        raise ValueError("The initial real Gaussian matrix must be positive definite")
    return 0.5*np.array([[c/d+a*s*s, -b/d+b*s*t],
                         [-b/d+b*s*t, a/d+c*t*t]])


def coefficients(s, t, a=2.0, b=1.0, c=2.0):
    d = a*c-b*b
    e = (1-d*s*t)**2+(a*s+c*t)**2
    return np.array([[a*a*s+b*b*t+d*d*s*t*t, b*(a*s+c*t)],
                     [b*(a*s+c*t), b*b*s+c*c*t+d*d*s*s*t]])/e


def conditional_leg(start, end, coordinate, a=2.0, b=1.0, c=2.0):
    """Exact CDF-preserving map for a leg varying one clock only."""
    i, j = coordinate, 1-coordinate
    if start[j] != end[j]:
        raise ValueError("A CDF leg can vary only its own clock")
    old, new = covariance(*start, a,b,c), covariance(*end, a,b,c)
    beta_old, beta_new = old[i,j]/old[j,j], new[i,j]/new[j,j]
    var_old = old[i,i]-old[i,j]**2/old[j,j]
    var_new = new[i,i]-new[i,j]**2/new[j,j]
    ratio = math.sqrt(var_new/var_old)
    result = np.eye(2)
    result[i,i] = ratio
    result[i,j] = beta_new-ratio*beta_old
    return result


def rectangle_maps(epsilon, a=2.0, b=1.0, c=2.0):
    xy = conditional_leg((epsilon,0.),(epsilon,epsilon),1,a,b,c) @ conditional_leg((0.,0.),(epsilon,0.),0,a,b,c)
    yx = conditional_leg((0.,epsilon),(epsilon,epsilon),0,a,b,c) @ conditional_leg((0.,0.),(0.,epsilon),1,a,b,c)
    return xy,yx


def smooth_map(eta, a=2.0, b=1.0, c=2.0, rtol=2e-13, atol=2e-15):
    """t1=u, t2=u+eta sin(pi u); both clock rates are strictly positive."""
    if abs(eta)*math.pi >= 1:
        raise ValueError("Both clocks must advance strictly")
    grid = np.linspace(0.,1.,1001)
    def ode(u,flat):
        t = u+eta*math.sin(math.pi*u)
        rates = np.array([1.,1.+eta*math.pi*math.cos(math.pi*u)])
        return (rates[:,None]*coefficients(u,t,a,b,c) @ flat.reshape(2,2)).reshape(-1)
    sol=solve_ivp(ode,(0.,1.),np.eye(2).reshape(-1),method="DOP853",rtol=rtol,atol=atol,t_eval=grid)
    if not sol.success:
        raise RuntimeError(sol.message)
    return grid,sol.y.T.reshape(-1,2,2),sol.nfev


def primary_clock_map(grid, eta):
    """Independent reconstruction of the main calculation's two clock curves."""
    def ode(u,flat):
        displacement=eta*math.sin(math.pi*u)/math.pi
        s,t=u+displacement,u-displacement
        rates=np.array([1+eta*math.cos(math.pi*u),1-eta*math.cos(math.pi*u)])
        return (rates[:,None]*coefficients(s,t) @ flat.reshape(2,2)).reshape(-1)
    sol=solve_ivp(ode,(0.,1.),np.eye(2).reshape(-1),method="DOP853",rtol=3e-14,atol=3e-16,t_eval=grid)
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.y.T.reshape(-1,2,2)


def symbolic_checks():
    a,b,c,s,t,x,y=sp.symbols("a b c s t x y",real=True)
    d=a*c-b*b
    denom=1-d*s*t+sp.I*(a*s+c*t)
    e=(1-d*s*t)**2+(a*s+c*t)**2
    w=sp.Matrix([[a+sp.I*d*t,b],[b,c+sp.I*d*s]])/denom
    sigma=sp.Matrix([[c/d+a*s*s,-b/d+b*s*t],[-b/d+b*s*t,a/d+c*t*t]])/2
    coeff=sp.Matrix([[a*a*s+b*b*t+d*d*s*t*t,b*(a*s+c*t)],
                     [b*(a*s+c*t),b*b*s+c*c*t+d*d*s*s*t]])/e
    checks=[]
    def zero(name,expression):
        if isinstance(expression,sp.MatrixBase):
            values=[sp.simplify(sp.factor(sp.together(v))) for v in expression]
        else:
            values=[sp.simplify(sp.factor(sp.together(expression)))]
        ok=all(v==0 for v in values)
        checks.append({"name":name,"passed":ok})
        if not ok:
            raise AssertionError((name,values))
    zero("explicit_kernel_inverse",(sp.Matrix([[c,-b],[-b,a]])/d+sp.I*sp.diag(s,t))*w-sp.eye(2))
    zero("real_kernel_covariance",sp.re(w)*2*sigma-sp.eye(2))
    zero("guidance_coefficients",sp.im(w)+coeff)
    zero("covariance_determinant",sigma.det()-e/(4*d))
    zero("kernel_no_zero_decomposition",e-(1+a*a*(s+b*b*t/(a*a))**2+d*(a*c+b*b)*t*t/(a*a)+d*d*s*s*t*t))
    for i,clock in enumerate((s,t)):
        projector=sp.zeros(2); projector[i,i]=1
        zero(f"schrodinger_kernel_clock_{i+1}",sp.I*w.diff(clock)-w*projector*w)
        zero(f"schrodinger_normalizer_clock_{i+1}",sp.diff(denom,clock)/denom-sp.I*w[i,i])
        j=1-i
        beta=sigma[i,j]/sigma[j,j]
        variance=sigma.det()/sigma[j,j]
        diagonal=sp.diff(variance,clock)/(2*variance)
        zero(f"conditional_cdf_diagonal_clock_{i+1}",diagonal-coeff[i,i])
        zero(f"conditional_cdf_cross_clock_{i+1}",sp.diff(beta,clock)-diagonal*beta-coeff[i,j])
    v=coeff*sp.Matrix([x,y])
    curv=sp.Matrix([-sp.diff(v[0],t)-v[1]*sp.diff(v[0],y),sp.diff(v[1],s)+v[0]*sp.diff(v[1],x)])
    curvature_matrix=sp.Matrix([[-b*b,-b*c],[a*b,b*b]])
    zero("initial_flow_commutator",curv.subs({s:0,t:0})-curvature_matrix*sp.Matrix([x,y]))
    zero("curvature_square",curvature_matrix**2+b*b*d*sp.eye(2))
    zero("curvature_determinant",curvature_matrix.det()-b*b*d)
    for i,clock in enumerate((s,t)):
        projector=sp.zeros(2); projector[i,i]=1
        generator=projector*coeff
        zero(f"covariance_equivariance_clock_{i+1}",sigma.diff(clock)-generator*sigma-sigma*generator.T)
    return checks


def main():
    checks=symbolic_checks()
    errors={}
    def near(name,error,tolerance):
        error=float(error)
        passed=bool(np.isfinite(error) and error<=tolerance)
        checks.append({"name":name,"passed":passed,"error":error,"tolerance":tolerance})
        errors[name]=error
        if not passed:
            raise AssertionError((name,error,tolerance))
    a,b,c=2.,1.,2.
    q0=np.array([1.,-.5])
    initial=covariance(0.,0.)
    final=covariance(1.,1.)
    xy,yx=rectangle_maps(1.)
    r=math.sqrt(5)
    xy_expected=np.array([[r,(r-1)/2],[r/2,(r+7)/4]])
    yx_expected=np.array([[(r+7)/4,r/2],[(r-1)/2,r]])
    near("exact_xy_map",np.max(np.abs(xy-xy_expected)),1e-14)
    near("exact_yx_map",np.max(np.abs(yx-yx_expected)),1e-14)
    for name,matrix in (("xy",xy),("yx",yx)):
        near(f"{name}_covariance",np.max(np.abs(matrix@initial@matrix.T-final)),2e-14)
        near(f"{name}_jacobian",abs(np.linalg.det(matrix)-math.sqrt(np.linalg.det(final)/np.linalg.det(initial))),2e-14)
    loop=np.linalg.solve(yx,xy)
    chol=np.linalg.cholesky(initial)
    whitened=np.linalg.solve(chol,loop@chol)
    near("closed_loop_covariance",np.max(np.abs(loop@initial@loop.T-initial)),2e-14)
    near("closed_loop_jacobian",abs(np.linalg.det(loop)-1.),2e-14)
    near("closed_loop_whitened_rotation",np.max(np.abs(whitened@whitened.T-np.eye(2))),2e-14)
    angle=math.atan2(whitened[1,0],whitened[0,0])
    epsilons=np.array([.2,.1,.05,.025,.0125])
    curv=np.array([[-b*b,-b*c],[a*b,b*b]])
    small_loop_errors=[]
    for eps in epsilons:
        pxy,pyx=rectangle_maps(float(eps))
        small_loop_errors.append(np.max(np.abs((pxy-pyx)/eps**2-curv)))
    small_loop_errors=np.asarray(small_loop_errors)
    near("small_loop_curvature_limit",small_loop_errors[-1],.002)
    near("small_loop_quadratic_remainder_scaling",max(abs(small_loop_errors[1:]/small_loop_errors[:-1]-.25)),.035)
    sep_xy,sep_yx=rectangle_maps(1.,2.,0.,1.3)
    near("separable_rectangular_path_independence",np.max(np.abs(sep_xy-sep_yx)),2e-14)
    sep_0=smooth_map(0.,2.,0.,1.3)[1][-1]
    sep_p=smooth_map(.2,2.,0.,1.3)[1][-1]
    sep_m=smooth_map(-.2,2.,0.,1.3)[1][-1]
    near("separable_smooth_path_independence",max(np.max(np.abs(sep_p-sep_0)),np.max(np.abs(sep_m-sep_0))),1e-11)
    arrays={"initial_point":q0,"initial_covariance":initial,"final_covariance":final,
            "rectangle_xy":xy,"rectangle_yx":yx,"closed_loop":loop,
            "whitened_loop":whitened,"epsilons":epsilons,
            "small_loop_curvature_errors":small_loop_errors}
    smooth_results=[]
    max_covariance_error=0.
    for name,eta in (("synchronous",0.),("clock_plus",.2),("clock_minus",-.2)):
        grid,flow,nfev=smooth_map(eta)
        endpoint=flow[-1]
        cov_errors=[]
        for u,matrix in zip(grid,flow):
            cov_errors.append(np.max(np.abs(matrix@initial@matrix.T-covariance(u,u+eta*math.sin(math.pi*u)))))
        error=max(cov_errors)
        max_covariance_error=max(max_covariance_error,error)
        near(f"{name}_covariance_all_times",error,2e-11)
        near(f"{name}_jacobian",abs(np.linalg.det(endpoint)-math.sqrt(np.linalg.det(final)/np.linalg.det(initial))),2e-11)
        fine_endpoint=smooth_map(eta,rtol=3e-14,atol=3e-16)[1][-1]
        near(f"{name}_tolerance_refinement",np.max(np.abs(endpoint-fine_endpoint)),2e-11)
        arrays[f"{name}_clock_grid"]=np.column_stack((grid,grid+eta*np.sin(math.pi*grid)))
        arrays[f"{name}_flow"]=flow
        arrays[f"{name}_trajectory"]=np.einsum("nij,j->ni",flow,q0)
        smooth_results.append({"name":name,"eta":eta,"minimum_clock_rate":1-abs(eta)*math.pi,
                               "endpoint_map":endpoint.tolist(),"endpoint_point":(endpoint@q0).tolist(),
                               "max_covariance_error":error,"nfev":nfev})
    synchronous=arrays["synchronous_flow"]
    grid=arrays["synchronous_clock_grid"][:,0]
    lambda_plus=np.sqrt(1+9*grid*grid)
    lambda_minus=np.sqrt(1+grid*grid)
    analytic=np.empty_like(synchronous)
    analytic[:,0,0]=analytic[:,1,1]=(lambda_plus+lambda_minus)/2
    analytic[:,0,1]=analytic[:,1,0]=(lambda_plus-lambda_minus)/2
    near("synchronous_global_exact_flow",np.max(np.abs(synchronous-analytic)),2e-11)
    plus=arrays["clock_plus_flow"][-1]
    minus=arrays["clock_minus_flow"][-1]
    smooth_delta=float(np.linalg.norm((plus-minus)@q0))
    checks.append({"name":"strictly_positive_clock_paths_have_distinct_endpoints","passed":smooth_delta>.1,"endpoint_distance":smooth_delta})
    # Synchronous oscillator eigenmodes never encounter a zero scale at any real t.
    long_times=np.array([-1e6,-100.,-1.,0.,1.,100.,1e6])
    scales=np.sqrt(1+np.outer(long_times**2,np.array([9.,1.])))
    checks.append({"name":"synchronous_scale_global_positive","passed":bool(np.min(scales)>=1.),"minimum_scale":float(np.min(scales))})
    arrays["global_time_samples"]=long_times
    arrays["global_synchronous_scales"]=scales
    main_script=ROOT/"work/found_numerics.py"
    main_receipt=ROOT/"work/found_numerics_20261018_release.json"
    main_data=ROOT/"work/found_numerics_20261018_release.npz"
    primary=json.loads(main_receipt.read_text(encoding="utf-8"))
    if primary["source_sha256"]!=digest(main_script) or primary["arrays_sha256"]!=digest(main_data):
        raise AssertionError("Primary evidence hash mismatch")
    stored=np.load(main_data)
    near("primary_initial_covariance",np.max(np.abs(stored["sigma0"]-initial)),1e-15)
    primary_maps={}
    for name,eta in (("synchronous",0.),("clock_plus",.6),("clock_minus",-.6)):
        grid=stored["s"]
        maps=primary_clock_map(grid,eta)
        primary_maps[name]=maps
        times=np.column_stack((grid+eta*np.sin(math.pi*grid)/math.pi,grid-eta*np.sin(math.pi*grid)/math.pi))
        target_cov=np.array([covariance(*times_i) for times_i in times])
        near(f"primary_{name}_clocks",np.max(np.abs(times-stored[name+"_times"])),2e-15)
        near(f"primary_{name}_all_flow_matrices",np.max(np.abs(maps-stored[name+"_flow"])),3e-11)
        near(f"primary_{name}_all_points",np.max(np.abs(maps@stored["q0"]-stored[name+"_path"])),3e-11)
        near(f"primary_{name}_all_covariances",np.max(np.abs(target_cov-stored[name+"_covariance"])),1e-14)
        near(f"primary_{name}_independent_equivariance",np.max(np.abs(maps@initial@maps.transpose(0,2,1)-target_cov)),5e-12)
    near("primary_rectangle_xy",np.max(np.abs(xy-stored["rectangle12_flow"])),3e-11)
    near("primary_rectangle_yx",np.max(np.abs(yx-stored["rectangle21_flow"])),3e-11)
    exact_scaled=[]
    for eps in stored["loop_epsilon"]:
        pxy,pyx=rectangle_maps(float(eps))
        exact_scaled.append((pxy-pyx)/eps**2)
    near("primary_small_rectangle_curvature",np.max(np.abs(np.array(exact_scaled)-stored["loop_curvature"])),2e-8)
    times=stored["global_time"]
    gplus=np.sqrt(1+9*times**2);gminus=np.sqrt(1+times**2)
    exact_global=np.empty_like(stored["global_sync_flow"])
    exact_global[:,0,0]=exact_global[:,1,1]=(gplus+gminus)/2
    exact_global[:,0,1]=exact_global[:,1,0]=(gplus-gminus)/2
    near("primary_global_synchronous_flow",np.max(np.abs(exact_global-stored["global_sync_flow"])),2e-14)
    near("primary_global_synchronous_points",np.max(np.abs(exact_global@stored["q0"]-stored["global_sync_path"])),2e-14)
    x,y=stored["density_x"],stored["density_y"]
    det_final=float(np.linalg.det(final))
    quadratic=(final[1,1]*x*x-2*final[0,1]*x*y+final[0,0]*y*y)/det_final
    density=np.exp(-quadratic/2)/(2*math.pi*math.sqrt(det_final))
    near("primary_endpoint_density",np.max(np.abs(density-stored["endpoint_density"])),3e-16)
    primary_delta=float(np.linalg.norm((primary_maps["clock_plus"][-1]-primary_maps["clock_minus"][-1])@stored["q0"]))
    near("primary_endpoint_distance",abs(primary_delta-primary["positive_clock_endpoint_distance"]),3e-11)
    primary_relative=np.linalg.solve(primary_maps["clock_minus"][-1],primary_maps["clock_plus"][-1])
    near("primary_relative_holonomy",np.max(np.abs(primary_relative-stored["relative_map"])),3e-11)
    np.savez_compressed(DATA,**arrays)
    receipt={
        "success":all(check["passed"] for check in checks),
        "model":"Two independent free Hamiltonians, entangled initial real Gaussian; hbar=m1=m2=1",
        "parameters":{"a":a,"b":b,"c":c,"d":a*c-b*b,"initial_point":q0.tolist()},
        "independent_method":"Explicit real covariance and rational velocities; conditional Gaussian CDF maps; no main-script import or numerical complex matrix inverse",
        "checks":checks,"check_count":len(checks),
        "rectangle":{"xy_map":xy.tolist(),"yx_map":yx.tolist(),"xy_endpoint":(xy@q0).tolist(),"yx_endpoint":(yx@q0).tolist(),
                     "endpoint_distance":float(np.linalg.norm((xy-yx)@q0)),"closed_loop_whitened_angle":angle,
                     "small_epsilon":epsilons.tolist(),"curvature_limit_errors":small_loop_errors.tolist()},
        "smooth_clocks":smooth_results,"smooth_endpoint_distance":smooth_delta,
        "maximum_covariance_error":max_covariance_error,
        "primary_review":{"script":{"path":str(main_script.relative_to(ROOT)).replace("\\","/"),"sha256":digest(main_script)},
                          "receipt":{"path":str(main_receipt.relative_to(ROOT)).replace("\\","/"),"sha256":digest(main_receipt)},
                          "data":{"path":str(main_data.relative_to(ROOT)).replace("\\","/"),"sha256":digest(main_data)},
                          "independent_positive_clock_endpoint_distance":primary_delta},
        "data":{"path":str(DATA.relative_to(ROOT)).replace("\\","/"),"sha256":digest(DATA),"arrays":len(arrays)},
        "script_sha256":digest(__file__),
        "versions":{"numpy":np.__version__,"scipy":scipy.__version__,"sympy":sp.__version__},
        "scope":"Finite free Gaussian model. Exact symbolic identities plus numerical ODE checks do not prove gravitational refoliation invariance, a continuum field measure, empirical Lorentz invariance, or singularity resolution."
    }
    OUT.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"success":receipt["success"],"checks":len(checks),"max_covariance_error":max_covariance_error,"smooth_endpoint_distance":smooth_delta,"output":str(OUT)},indent=2))
    if not receipt["success"]:
        raise AssertionError("Verification failed")


if __name__=="__main__":
    main()
