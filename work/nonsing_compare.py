"""Independent, source-bound comparison of two black-bounce Dirac solvers.

Imports neither producer.  The DG polynomial is evaluated directly on the
characteristic grid, at exactly shared times.  No density is renormalized.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import simpson, cumulative_simpson
from scipy.interpolate import CubicSpline, PchipInterpolator
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sampler(edges, nodes, points):
    """Evaluate the actual cell polynomial, including nonuniform cells."""
    points = np.asarray(points)
    cell = np.clip(np.searchsorted(edges, points, side='right')-1, 0, len(edges)-2)
    xi = 2*(nodes[0]-(edges[0]+edges[1])/2)/(edges[1]-edges[0])
    local = 2*(points-(edges[cell]+edges[cell+1])/2)/(edges[cell+1]-edges[cell])
    bary = np.array([1/np.prod(xi[i]-np.delete(xi, i)) for i in range(len(xi))])
    delta = local[:, None]-xi[None, :]
    exact = abs(delta)<1e-12
    w = bary[None, :]/np.where(exact, 1., delta)
    w /= w.sum(axis=1, keepdims=True)
    for i in np.flatnonzero(exact.any(axis=1)):
        w[i] = exact[i].astype(float)
    return lambda state: np.sum(state[..., :, cell, :]*w, axis=-1)


def outside_mass(states, edges, nodes, left, right):
    """Six-point Gauss integrates squared degree-five DG polynomials exactly."""
    x, w = leggauss(6)
    total = np.zeros(len(states))
    for lower, upper in ((edges[0], left), (right, edges[-1])):
        points, weights = [], []
        for a, b in zip(edges[:-1], edges[1:]):
            lo, hi = max(a, lower), min(b, upper)
            if hi>lo:
                points.extend((lo+hi)/2+(hi-lo)*x/2)
                weights.extend((hi-lo)*w/2)
        if points:
            evaluate = sampler(edges, nodes, np.array(points))
            weights = np.array(weights)
            for i, state in enumerate(states):
                total[i] += np.sum(abs(evaluate(state))**2*weights)
    return total


def absolute_spline_integral(times, signed_rate):
    """Integral of |signed_rate|, splitting at cubic-spline zeros.

    Proper time has a cusp where Re(psi+*psi-) changes sign; integrating
    the smooth signed rate before splitting avoids sampling that cusp.
    """
    out = np.zeros_like(signed_rate)
    for k in range(signed_rate.shape[1]):
        spline = CubicSpline(times, signed_rate[:, k])
        primitive = spline.antiderivative()
        roots = spline.roots(extrapolate=False)
        for i, (a, b) in enumerate(zip(times[:-1], times[1:])):
            cuts = np.r_[a, roots[(roots>a)&(roots<b)], b]
            out[i+1, k] = out[i, k]+np.sum(abs(np.diff(primitive(cuts))))
    return out


def error(a, b):
    assert a.shape == b.shape
    assert np.isfinite(a).all() and np.isfinite(b).all()
    return dict(max_absolute=float(np.max(abs(a-b))),
                final_absolute=np.abs(a[-1]-b[-1]).tolist())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--main-tag', default='20261018_verified')
    parser.add_argument('--dg-tag', default='20261018_final')
    parser.add_argument('--output-tag', default='20261018')
    args = parser.parse_args()
    files = dict(main_json=ROOT/'work'/f'nonsing_bohm_{args.main_tag}.json',
        main_npz=ROOT/'work'/f'nonsing_bohm_{args.main_tag}.npz',
        main_source=ROOT/'work/nonsing_bohm.py',
        dg_json=ROOT/'work'/f'nonsing_independent_{args.dg_tag}.json',
        dg_npz=ROOT/'work'/f'nonsing_independent_{args.dg_tag}.npz',
        dg_source=ROOT/'work/nonsing_independent.py')
    inputs = {name: dict(path=p.relative_to(ROOT).as_posix(), sha256=sha(p))
              for name, p in files.items()}
    meta = {k: json.loads(files[k+'_json'].read_text(encoding='utf-8')) for k in ('main', 'dg')}
    checks = {}
    for k in ('main', 'dg'):
        checks[k+'_source_hash'] = meta[k]['source_sha256']==inputs[k+'_source']['sha256']
        checks[k+'_arrays_hash'] = meta[k]['arrays_sha256']==inputs[k+'_npz']['sha256']
        checks[k+'_producer_checks'] = meta[k]['all_checks_pass']
    main = np.load(files['main_npz'])
    dg = np.load(files['dg_npz'])
    times, r = main['times'], main['r']
    assert np.max(abs(times-dg['times']))<1e-12
    assert np.array_equal(main['quantile_labels'], dg['labels'])
    prefix = 'c1440_'
    states, edges, nodes = (dg[prefix+k] for k in ('states', 'edges', 'nodes'))
    evaluate = sampler(edges, nodes, r)
    metric = {k: [] for k in ('spinor_L2', 'density_L1', 'density_L2', 'current_L1', 'current_L2')}
    store_q, store_j, reconstruction = 0., 0., 0.
    v = np.sqrt(2/np.sqrt(r*r+1))
    mainpsi = main['psi']
    for i, state in enumerate(states):
        p = evaluate(state).T
        m = mainpsi[i]
        qd = np.sum(abs(p)**2, axis=1)
        qm = np.sum(abs(m)**2, axis=1)
        jd = (1-v)*abs(p[:, 0])**2+(-1-v)*abs(p[:, 1])**2
        jm = (1-v)*abs(m[:, 0])**2+(-1-v)*abs(m[:, 1])**2
        metric['spinor_L2'].append(float(np.sqrt(simpson(np.sum(abs(p-m)**2, axis=1), x=r))))
        for name, diff in (('density', qd-qm), ('current', jd-jm)):
            metric[name+'_L1'].append(float(simpson(abs(diff), x=r)))
            metric[name+'_L2'].append(float(np.sqrt(simpson(diff*diff, x=r))))
        store_q = max(store_q, float(np.max(abs(main['q'][i]-qm))))
        store_j = max(store_j, float(np.max(abs(main['j'][i]-jm))))
        reconstruction = max(reconstruction, float(abs(simpson(qm, x=r)-main['norm'][i])))
    maxima = {name: float(max(values)) for name, values in metric.items()}
    outside = outside_mass(states, edges, nodes, r[0], r[-1])
    qr = dg[prefix+'quantiles']
    phi = dg[prefix+'azimuthal_angles']
    phi_half = cumulative_simpson(dg[prefix+'angular_velocities'][::2],
                                 x=times[::2], axis=0, initial=0.)
    phi_quad = float(np.max(abs(phi[::2]-phi_half)))
    signed = np.empty_like(qr)
    for i, state in enumerate(states):
        p = sampler(edges, nodes, qr[i])(state)
        signed[i] = 2*np.real(p[0].conj()*p[1])/np.sum(abs(p)**2, axis=0)
    tau = absolute_spline_integral(times, signed)
    tau_half = absolute_spline_integral(times[::2], signed[::2])
    direct = main['direct_paths'].transpose(2, 0, 1)
    curves = dict(radial_quantiles=error(main['curves'].T, qr),
        direct_radial=error(direct[:, :, 0], qr),
        direct_azimuthal=error(direct[:, :, 1], phi),
        direct_proper_time=error(direct[:, :, 2], tau))
    events=[]
    for k in range(5):
        curve = PchipInterpolator(times, qr[:, k])
        events.append([float(brentq(lambda t: curve(t)-level, times[0], times[-1]))
                       for level in (np.sqrt(3), 0., -np.sqrt(3))])
    root_events=np.array([[e['T'] for e in row] for row in meta['main']['events']])
    max_event=float(np.max(abs(np.array(events)-root_events)))
    norm_error=float(np.max(abs(main['norm']-dg[prefix+'norms'])))
    tau_quad=float(np.max(abs(tau[::2]-tau_half)))
    thresholds = dict(spinor_L2=2e-5, density_L1=1e-5, density_L2=1e-5,
        current_L1=2e-5, current_L2=2e-5, norm=1e-6,
        radial_quantiles=3e-5, direct_radial=5e-5, direct_azimuthal=1e-4,
        direct_proper_time=2e-4, crossing_times=1e-4,
        exterior_mass=1e-12, proper_time_quadrature=2e-4, azimuthal_quadrature=5e-4)
    for key, value in maxima.items():
        checks[key+'_agreement'] = value<thresholds[key]
    for key, value in curves.items():
        checks[key+'_agreement'] = value['max_absolute']<thresholds[key]
    checks.update(norm_agreement=norm_error<thresholds['norm'],
        crossing_time_agreement=max_event<thresholds['crossing_times'],
        negligible_DG_mass_outside_main_domain=float(max(outside))<thresholds['exterior_mass'],
        proper_time_quadrature=tau_quad<thresholds['proper_time_quadrature'],
        azimuthal_quadrature=phi_quad<thresholds['azimuthal_quadrature'],
        stored_fields_consistent=max(store_q, store_j, reconstruction)<1e-12,
        exact_shared_times=True, exact_shared_labels=True)
    results = dict(profile_maxima=maxima, time_series=dict(times=times.tolist(), **metric),
        curves=curves, max_norm_difference=norm_error, max_mass_outside_main_domain=float(max(outside)),
        proper_time_quadrature_difference=tau_quad, azimuthal_quadrature_difference=phi_quad,
        DG_crossing_times=events,
        max_crossing_time_difference=max_event, main_stored_density_error=store_q,
        main_stored_current_error=store_j, main_norm_reconstruction_error=reconstruction,
        DG_final_proper_times=tau[-1].tolist(), DG_final_quantiles=qr[-1].tolist(),
        DG_final_azimuthal_angles=phi[-1].tolist())
    payload=dict(schema='independent-black-bounce-comparison-v1', source_sha256=sha(__file__),
        inputs=inputs, input_hashes={v['path']:v['sha256'] for v in inputs.values()},
        methods='Characteristic/Strang versus unsplit nonuniform degree-5 SBP/DG sparse exponential',
        comparison='Actual DG cell polynomials evaluated on every main grid point at 321 exact common times; no probability renormalization',
        proper_time_method='Integral of absolute cubic spline of smooth signed 2 Re(psi+*psi-)/q, split at zeros; checked against every second time sample',
        thresholds=thresholds, results=results, checks={k:bool(v) for k,v in checks.items()},
        check_count=len(checks), all_checks_pass=bool(all(checks.values())))
    output=ROOT/'work'/f'nonsing_comparison_{args.output_tag}.json'
    assert not output.exists(), 'Archived reports are immutable; choose a fresh tag.'
    output.write_text(json.dumps(payload, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(output=str(output), checks=payload['checks'], profile_maxima=maxima,
        curves=curves, max_norm_difference=norm_error, max_exterior_mass=float(max(outside)),
        max_event_difference=max_event, proper_time_quadrature_difference=tau_quad), indent=2))
    assert payload['all_checks_pass'], {k:v for k,v in checks.items() if not v}


if __name__=='__main__':
    main()
