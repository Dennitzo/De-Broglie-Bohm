"""Independent spectral, numerical and manuscript audit for the scalar field.

The oscillator is propagated in a Hermite/Fock basis, independently of the
Gaussian-width/phase evolution in quantum_field_model.py. No phase fitting or
renormalization of the truncated expansion is performed. No PDF is generated.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
from datetime import datetime, timezone

import numpy as np
from scipy.special import roots_hermite, erfc

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def hermite_basis(omega, q, count):
    z = np.sqrt(omega)*np.asarray(q)
    basis = np.empty((count,len(z)))
    basis[0] = (omega/np.pi)**.25*np.exp(-z*z/2)
    if count > 1:
        basis[1] = np.sqrt(2)*z*basis[0]
    for n in range(2,count):
        basis[n] = np.sqrt(2/n)*z*basis[n-1]-np.sqrt((n-1)/n)*basis[n-2]
    return basis


def gaussian_wave(q,t,omega=np.sqrt(2),mu0=2.,p0=0.,r=.65):
    angle = omega*t
    c,s = np.cos(angle),np.sin(angle)
    mu = mu0*c+p0*s/omega
    p = p0*c-omega*mu0*s
    a,b = np.exp(2*r)/(2*omega),np.exp(-2*r)/(2*omega)
    variance = a*c*c+b*s*s
    dilation = omega*(b-a)*s*c/variance
    # Positive real part of z*exp(-i angle) gives a global argument correction.
    kappa = np.exp(-2*r)
    chi = angle+np.arctan2((kappa-1)*s*c,c*c+kappa*s*s)
    theta = .5*(mu*p-mu0*p0)-chi/2
    y = q-mu
    return (2*np.pi*variance)**(-.25)*np.exp(-y*y/(4*variance)+1j*(p*y+dilation*y*y/2+theta))


def spectral_check():
    omega = np.sqrt(2)
    count = 96
    def coefficients(order):
        nodes,weights = roots_hermite(order)
        q = nodes/np.sqrt(omega)
        effective_weights = np.exp(np.log(weights)+nodes*nodes)/np.sqrt(omega)
        return hermite_basis(omega,q,count) @ (gaussian_wave(q,0)*effective_weights)
    coeff = coefficients(256)
    coefficient_error = float(np.max(abs(coeff-coefficients(192))))
    q = np.linspace(-8,8,1601)
    times = np.array([0.,.7,1.2,np.pi/omega-1e-6,np.pi/omega,np.pi/omega+1e-6,2.4])
    basis = hermite_basis(omega,q,count)
    exact = np.stack([gaussian_wave(q,t) for t in times])
    convergence = []
    for n in (16,32,64,96):
        phases = np.exp(-1j*times[:,None]*omega*(np.arange(n)[None,:]+.5))
        spectral = (phases*coeff[None,:n]) @ basis[:n]
        convergence.append({'levels':n,'maximum_absolute_wave_error':float(np.max(abs(spectral-exact))),
                            'maximum_l2_wave_error_on_minus8_8':float(np.sqrt(np.max(np.trapezoid(abs(spectral-exact)**2,x=q,axis=1)))),
                            'probability_missing_from_expansion':float(1-np.sum(abs(coeff[:n])**2))})
    result = {'method':'Hermite/Fock expansion with independent Gauss-Hermite initial projection',
              'omega':float(omega),'mu0':2.,'p0':0.,'r':.65,'times':times.tolist(),
              'projection_quadrature_orders':[192,256],'projection_coefficient_discrepancy':coefficient_error,
              'convergence':convergence,'phase_aligned_or_fitted':False,
              'normalization_adjusted':False}
    arrays = {'spectral_q':q,'spectral_times':times,'spectral_coefficients':coeff,
              'spectral_exact_gaussian':exact,'spectral_fock_96':spectral}
    return result,arrays


def continuum_checks():
    ell,mass,volume = .55,1.,(2*np.pi)**3
    records=[]
    for K in (4,6,8,16):
        v=np.arange(-K,K+1)
        x,y,z=np.meshgrid(v,v,v,indexing='ij')
        n2=x*x+y*y+z*z
        vacuum=1/(2*volume*np.sqrt(n2+mass*mass))
        records.append({'K':K,'modes':int((2*K+1)**3),
                        'raw_vacuum_variance':float(vacuum.sum()),
                        'smoothed_vacuum_variance':float((np.exp(-ell*ell*n2)*vacuum).sum()),
                        'rigorous_infinite_tail_variance_bound':float(3/(2*mass*volume)*(1+np.sqrt(np.pi)/ell)**2*np.sqrt(np.pi)/ell*erfc(ell*K))})
    return records


def stored_data_checks(tag):
    """Reconstruct physical-space fields by direct real basis sums, not FFT."""
    metrics = json.loads((ROOT/f'work/quantum_field_{tag}.json').read_text(encoding='utf-8'))
    path = ROOT/f'work/quantum_field_{tag}.npz'
    arrays = np.load(path, allow_pickle=False)
    n, kind = arrays['mode_vectors'], arrays['mode_kinds']
    n2 = (n*n).sum(axis=1)
    w = np.sqrt(n2+1.)
    r = np.where(n2 <= 2,.65,0.)
    assert len(n) == 4913 and int((r != 0).sum()) == 19
    assert kind[0] == 'zero' and not n[0].any()
    assert np.array_equal(n[1::2],n[2::2])
    assert np.all(kind[1::2] == 'cos') and np.all(kind[2::2] == 'sin')
    half = {tuple(v) for v in n[1::2]}
    full = half | {tuple(-np.array(v)) for v in half} | {(0,0,0)}
    assert len(full) == 4913 and all(max(abs(a) for a in v) <= 8 for v in full)
    assert all(next(a for a in v if a) > 0 for v in half)
    xi = np.random.Generator(np.random.PCG64(20261017)).standard_normal(len(n))
    assert np.array_equal(xi,arrays['xi'])
    assert np.array_equal(w,arrays['omega']) and np.array_equal(r,arrays['squeeze_r'])
    labels = {(tuple(v),k):i for i,(v,k) in enumerate(zip(n,kind))}
    mu0,p0 = np.zeros(len(n)),np.zeros(len(n))
    for label,value in [(((0,0,0),'zero'),1.),(((1,0,0),'cos'),2.),
                        (((0,1,0),'sin'),1.5),(((0,0,1),'cos'),-1.)]:
        mu0[labels[label]] = value
    for label,value in [(((1,0,0),'sin'),1.25),(((0,1,0),'cos'),-.75)]:
        p0[labels[label]] = value
    assert np.array_equal(mu0,arrays['mu0']) and np.array_equal(p0,arrays['pi0'])
    def exact(t):
        c,s = np.cos(w*t),np.sin(w*t)
        mu = mu0*c+p0*s/w
        sigma = np.sqrt((np.exp(2*r)*c*c+np.exp(-2*r)*s*s)/(2*w))
        return mu,sigma
    volume = (2*np.pi)**3
    smoothing = np.exp(-.55**2*n2/2)
    assert np.array_equal(smoothing,arrays['smoothing'])
    # Boundary points and interior points; avoids reusing agent's Fourier code.
    indices = np.array([(0,0,0),(47,47,47),(0,24,47),(24,24,24),
                        (7,13,31),(21,4,9),(46,1,23),(12,16,40)])
    points = 2*np.pi*indices/48
    angles = points @ n.T
    basis = np.where(kind[None,:] == 'sin',np.sin(angles),np.cos(angles))*np.sqrt(2/volume)
    basis[:,0] = 1/np.sqrt(volume)
    field_error,coordinate_error = 0.,0.
    for t in (0.,1.2):
        mu,sigma = exact(t)
        q = mu+sigma*xi
        coordinate_error = max(coordinate_error,float(np.max(abs(q-arrays[f'mode_coordinates_t{t:g}']))))
        for name,coeff in [('mean',mu),('actual',q)]:
            direct = basis @ (coeff*smoothing)
            stored = arrays[f'field_{name}_t{t:g}'][tuple(indices.T)]
            field_error = max(field_error,float(np.max(abs(direct-stored))))
    dynamic = n2 <= 2
    xis = np.stack([xi,np.sin(np.arange(len(n))*.71),np.cos(np.arange(len(n))*.31)])
    rk_errors=[]
    for dt in (.08,.04,.02):
        ts = arrays[f'rk4_t_dt{dt:g}']
        closed = np.stack([(exact(t)[0]+exact(t)[1]*xis)[:,dynamic] for t in ts])
        error = float(np.max(abs(closed-arrays[f'rk4_dynamic_modes_dt{dt:g}'])))
        rk_errors.append({'dt':dt,'independent_max_error':error})
    energy = float(8.8125+(1+6*np.sqrt(2)+12*np.sqrt(3))*np.sinh(.65)**2)
    energy_error = float(np.max(abs(arrays['energy_excitation']-energy)))
    # Independently established Gaussian/Fock solution is also the actual code's wave.
    spec = importlib.util.spec_from_file_location('field_model_audited',ROOT/'work/quantum_field_model.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    model = module.GaussianField()
    index = labels[((1,0,0),'cos')]
    wave_error = 0.
    for t in (0.,.7,1.2,np.pi/np.sqrt(2)-1e-6,np.pi/np.sqrt(2),np.pi/np.sqrt(2)+1e-6,2.4):
        for q in np.linspace(-7,7,29):
            actual = np.exp(model.logpsi(t,np.array([q]),np.array([index])))
            wave_error = max(wave_error,float(abs(actual-gaussian_wave(q,t))))
    result = {'checked_basis_coordinates':len(n),'squeezed_modes':int(dynamic.sum()),
              'direct_real_basis_vs_fft_max_error':field_error,
              'stored_mode_coordinates_error':coordinate_error,'rk4_recomputed':rk_errors,
              'excitation_energy_independent':energy,'stored_energy_max_error':energy_error,
              'code_wave_vs_independent_gaussian_error':wave_error,
              'original_acceptance_checks_passed':sum(metrics['acceptance_checks'].values()),
              'model_source_hash_matches':sha(ROOT/'work/quantum_field_model.py') == metrics['provenance']['source_sha256'],
              'raw_array_hash_matches':sha(path) == metrics['provenance']['arrays_sha256']}
    assert field_error < 2e-12 and coordinate_error < 2e-12
    assert energy_error < 2e-10 and wave_error < 2e-12
    assert all(abs(row['independent_max_error']-old['max_absolute_error']) < 2e-12
               for row,old in zip(rk_errors,metrics['rk4_convergence']))
    assert result['original_acceptance_checks_passed'] == 22
    assert result['model_source_hash_matches'] and result['raw_array_hash_matches']
    return result


def formal_audit():
    receipt = json.loads((ROOT/'work/lean/quantum_field_proof_verification.json').read_text(encoding='utf-8'))
    assert receipt['success'] and receipt['formalVerification'] == 'KernelAccepted'
    assert receipt['theoremCount'] == 37 and receipt['auditedTheoremConstantCount'] == 69
    assert receipt['checkerSourceSha256'] == sha(ROOT/'work/lean/check_quantum_field_proofs.py')
    counts=[]
    for source in receipt['sources']:
        assert sha(ROOT/source['source']) == source['sourceSha256']
        assert source['kernelAccepted'] and source['exitCode'] == 0
        assert not source['unexpectedAxioms'] and not source['sourceContainsForbiddenToken']
        assert all(set(p['axioms']) <= {'propext','Classical.choice','Quot.sound'} for p in source['proofs'])
        names = {p['declaration'] for p in source['proofs']}
        assert set(source['expectedTheorems']) <= names
        counts.append({'source':source['source'],'explicit':len(source['expectedTheorems']),
                       'audited_constants':len(source['proofs']),'source_sha256':source['sourceSha256']})
    assert sum(r['explicit'] for r in counts) == 37 and sum(r['audited_constants'] for r in counts) == 69
    return {'receipt_hash':sha(ROOT/'work/lean/quantum_field_proof_verification.json'),
            'sources':counts,'kernel_receipt_matches_current_sources':True,
            'lean_version':receipt['leanVersion'],'mathlib_revision':receipt['mathlibRevision']}


def manuscript_audit(katex, pending_output):
    path = ROOT/'Publikation.md'
    text = path.read_text(encoding='utf-8')
    old = (ROOT/'snapshots/Publikation-vor-quantenfeld-20261017.md').read_text(encoding='utf-8')
    assert text.splitlines()[0] == '# Bohmsche Mechanik'
    old_chapters = old[old.index('## 1. '):old.index('## 12. Literatur')]
    new_chapters = text[text.index('## 1. '):text.index('## 12. Bohmsches')]
    assert old_chapters == new_chapters
    assert '## 13. Literatur und Daten' in text
    assert '### 13.1 Fachliteratur' in text and '### 13.2 Forschungsdaten' in text
    local_links = [p for p in re.findall(r'\]\(([^)]+)\)',text) if not re.match(r'https?://',p)]
    # This receipt is published only after the complete audit passes.
    missing = [p for p in local_links if not (ROOT/p).is_file() and (ROOT/p) != pending_output]
    assert not missing, missing
    without_code = re.sub(r'```[\s\S]*?```','',text)
    without_code = re.sub(r'`[^`\n]+`','',without_code)
    math = []
    for match in re.finditer(r'\$\$([\s\S]*?)\$\$|(?<!\$)\$([^\n$]+)\$(?!\$)',without_code):
        math.append({'tex':match.group(1) if match.group(1) is not None else match.group(2),
                     'display':match.group(1) is not None})
    node_script = r'''const fs=require('fs');const k=require(process.argv[1]);
const data=JSON.parse(fs.readFileSync(0,'utf8'));const errors=[];
for(let i=0;i<data.length;i++){try{k.renderToString(data[i].tex,{displayMode:data[i].display,throwOnError:true,strict:'error'});}catch(e){errors.push({index:i,error:String(e)});}}
process.stdout.write(JSON.stringify({formulas:data.length,errors}));process.exitCode=errors.length?1:0;'''
    proc = subprocess.run(['node','-e',node_script,str(katex)],input=json.dumps(math),
                          text=True,capture_output=True,encoding='utf-8',check=True)
    rendered = json.loads(proc.stdout)
    # Offline viewer scripts must parse, without running an external network service.
    html = (ROOT/'figures/quantum_field_20261017.html').read_text(encoding='utf-8')
    scripts = re.findall(r'<script(?:\s[^>]*)?>([\s\S]*?)</script>',html)
    assert scripts
    for script in scripts:
        subprocess.run(['node','--check'],input=script,text=True,capture_output=True,encoding='utf-8',check=True)
    assert not re.search(r'<script[^>]+src=[\"\']https?://',html)
    return {'publication_sha256':sha(path),'previous_chapters_1_to_11_unchanged':True,
            'valid_local_links':len(local_links),'katex':rendered,
            'offline_html_scripts_syntax_checked':len(scripts)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tag',default='20261017',help='Existing quantum_field run to audit')
    parser.add_argument('--output-tag',default='20261017',help='New immutable audit output tag')
    parser.add_argument('--katex',type=Path,default=ROOT.parent/'Missum/src/Missum.App/Assets/DocumentRendering/vendor/katex/0.16.10/katex.min.js')
    args=parser.parse_args()
    out=ROOT/f'work/quantum_field_independent_verification_{args.output_tag}'
    if out.with_suffix('.json').exists() or out.with_suffix('.npz').exists():
        parser.error('Audit output already exists; choose a new --output-tag.')
    spectral,arrays=spectral_check()
    assert spectral['projection_coefficient_discrepancy'] < 2e-12
    errors=[r['maximum_absolute_wave_error'] for r in spectral['convergence']]
    assert all(b<a for a,b in zip(errors,errors[1:])) and errors[-1] < 2e-8
    continuum=continuum_checks()
    metrics=json.loads((ROOT/f'work/quantum_field_{args.tag}.json').read_text(encoding='utf-8'))
    for row in continuum:
        old=next(v for v in metrics['uv_cutoff'] if v['K'] == row['K'])
        assert abs(row['raw_vacuum_variance']-old['vacuum_point_variance_raw']) < 2e-12
        assert abs(row['smoothed_vacuum_variance']-old['vacuum_point_variance_smoothed']) < 2e-12
    result={'schema':'bohm-quantum-field-independent-audit-v1',
            'checked_at_utc':datetime.now(timezone.utc).isoformat(),
            'spectral_propagation':spectral,'continuum':continuum,
            'stored_data':stored_data_checks(args.tag),'formal':formal_audit(),
            'manuscript':manuscript_audit(args.katex,out.with_suffix('.json'))}
    sources=list((ROOT/'inputs').glob('quantum_field_source_*.html'))
    artifacts=[ROOT/f'work/quantum_field_{args.tag}.json',ROOT/f'work/quantum_field_{args.tag}.npz',
               ROOT/'work/quantum_field_model.py',Path(__file__),ROOT/'work/lean/check_quantum_field_proofs.py']
    artifacts += [ROOT/f'figures/quantum_field_{args.tag}.{ext}' for ext in ('png','svg','html')]
    result['source_archive_hashes']={str(p.relative_to(ROOT)).replace('\\','/'):sha(p) for p in sources}
    result['artifact_hashes']={str(p.relative_to(ROOT)).replace('\\','/'):sha(p) for p in artifacts}
    np.savez_compressed(out.with_suffix('.npz'),**arrays)
    result['independent_arrays_sha256']=sha(out.with_suffix('.npz'))
    result['success']=True
    out.with_suffix('.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({'success':True,'output':str(out.with_suffix('.json')),
                      'spectral_error':errors[-1],'direct_field_error':result['stored_data']['direct_real_basis_vs_fft_max_error'],
                      'formulas':result['manuscript']['katex']['formulas']},indent=2))


if __name__ == '__main__':
    main()
