"""Compare independently generated characteristic and DG Dirac data.

This script imports neither producer.  It reconstructs density/current,
uses exactly shared grid points, and binds each actual input by SHA-256.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.integrate import simpson

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def nearest_indices(source, target):
    indices = np.searchsorted(source, target)
    indices = np.clip(indices, 0, len(source)-1)
    previous = np.maximum(indices-1, 0)
    indices = np.where(abs(source[previous]-target)<abs(source[indices]-target),
                       previous, indices)
    assert np.max(abs(source[indices]-target)) < 2e-11
    return indices


def finite_difference(a, b):
    assert a.shape == b.shape
    keep = np.isfinite(a)&np.isfinite(b)
    return dict(max_absolute=float(np.max(abs(a[keep]-b[keep]))),
                shared_finite_count=int(keep.sum()),
                unmatched_finite_count=int(np.count_nonzero(np.isfinite(a)^np.isfinite(b))))


def compare_channel(root_data, dg_data, kappa):
    prefix = '' if kappa else 'kappa0_'
    rr = root_data[prefix+'r']
    rt = root_data[prefix+'times']
    dg_r_indices = nearest_indices(dg_data['radii'], rr)
    dg_t_indices = nearest_indices(dg_data['c640_times'], rt)
    profile_times = dg_data['output_times']
    if kappa:
        root_profiles = root_data['psi'][nearest_indices(rt, profile_times)]
    else:
        root_profiles = root_data['kappa0_psi'][nearest_indices(
            root_data['kappa0_profile_times'], profile_times)]
    dg_profiles = dg_data['c640_psi'][:, :, dg_r_indices].transpose(0, 2, 1)
    assert root_profiles.shape == dg_profiles.shape
    root_density = np.sum(abs(root_profiles)**2, axis=-1)
    dg_density = np.sum(abs(dg_profiles)**2, axis=-1)
    velocity = np.array([1., -1.])[None, None, :]-np.sqrt(2./rr)[None, :, None]
    root_current = np.sum(velocity*abs(root_profiles)**2, axis=-1)
    dg_current = np.sum(velocity*abs(dg_profiles)**2, axis=-1)
    spinor_l2 = np.sqrt(simpson(np.sum(abs(root_profiles-dg_profiles)**2,
                                      axis=-1), x=rr, axis=-1))
    density_l1 = simpson(abs(root_density-dg_density), x=rr, axis=-1)
    density_l2 = np.sqrt(simpson((root_density-dg_density)**2, x=rr, axis=-1))
    current_l1 = simpson(abs(root_current-dg_current), x=rr, axis=-1)
    current_l2 = np.sqrt(simpson((root_current-dg_current)**2, x=rr, axis=-1))
    profile_metrics = dict(times=profile_times.tolist(), spinor_L2=spinor_l2.tolist(),
                           density_L1=density_l1.tolist(), density_L2=density_l2.tolist(),
                           current_L1=current_l1.tolist(), current_L2=current_l2.tolist(),
                           max_spinor_L2=float(max(spinor_l2)),
                           max_density_L1=float(max(density_l1)),
                           max_density_L2=float(max(density_l2)),
                           max_current_L1=float(max(current_l1)),
                           max_current_L2=float(max(current_l2)))
    dg_curves = dg_data['c640_quantiles'][dg_t_indices].T
    root_curves = root_data['quantile_r' if kappa else 'kappa0_quantile_r']
    radial = finite_difference(root_curves, dg_curves)
    volume = float(np.max(abs(root_data[prefix+'norm']-dg_data['c640_norms'][dg_t_indices])))
    absorption = float(np.max(abs(root_data[prefix+'absorbed']-dg_data['c640_inner_loss'][dg_t_indices])))
    root_reconstructed_norm = simpson(root_density, x=rr, axis=-1)
    root_norm_at_profiles = root_data[prefix+'norm'][nearest_indices(rt, profile_times)]
    stored_density_error = float(np.max(abs(dg_density-dg_data['c640_density'][:, dg_r_indices])))
    stored_current_error = float(np.max(abs(dg_current-dg_data['c640_current'][:, dg_r_indices])))
    result = dict(kappa=kappa, profiles=profile_metrics, radial_quantiles=radial,
                  max_norm_difference=volume, max_absorbed_difference=absorption,
                  stored_DG_density_error=stored_density_error,
                  stored_DG_current_error=stored_current_error,
                  root_profile_norm_reconstruction_error=float(np.max(abs(
                      root_reconstructed_norm-root_norm_at_profiles))))
    if kappa:
        dg_phi = dg_data['c640_azimuthal_angles'][dg_t_indices].T
        result['angular_quantiles'] = finite_difference(root_data['quantile_phi'], dg_phi)
        result['angular_rates'] = finite_difference(root_data['quantile_phi_rate'],
                                                     dg_data['c640_angular_velocities'][dg_t_indices].T)
        result['direct_radial_against_DG'] = finite_difference(root_data['direct_r'], dg_curves)
        result['direct_angular_against_DG'] = finite_difference(root_data['direct_phi'], dg_phi)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root-tag', default='20261018_final')
    parser.add_argument('--kappa0-tag', default='20261018_final')
    parser.add_argument('--kappa1-tag', default='kappa1_20261018_final')
    parser.add_argument('--output-tag', default='20261018')
    args = parser.parse_args()
    files = dict(root_json=ROOT/'work'/f'massive_bohm_{args.root_tag}.json',
                 root_npz=ROOT/'work'/f'massive_bohm_{args.root_tag}.npz',
                 kappa0_json=ROOT/'work'/f'massive_independent_{args.kappa0_tag}.json',
                 kappa0_npz=ROOT/'work'/f'massive_independent_{args.kappa0_tag}.npz',
                 kappa1_json=ROOT/'work'/f'massive_independent_{args.kappa1_tag}.json',
                 kappa1_npz=ROOT/'work'/f'massive_independent_{args.kappa1_tag}.npz',
                 root_source=ROOT/'work/massive_bohm.py',
                 root_suite=ROOT/'work/massive_suite.py',
                 kappa0_source=ROOT/'work/massive_independent_kappa0_source.py',
                 kappa1_source=ROOT/'work/massive_independent.py')
    inputs = {name:dict(path=path.relative_to(ROOT).as_posix(), sha256=sha(path))
              for name, path in files.items()}
    metadata = {name:json.loads(files[name].read_text(encoding='utf-8'))
                for name in ('root_json', 'kappa0_json', 'kappa1_json')}
    checks = dict(root_arrays_hash=metadata['root_json']['arrays_sha256']==inputs['root_npz']['sha256'],
                  root_source_hash=metadata['root_json']['source_sha256']==inputs['root_source']['sha256'],
                  root_suite_hash=metadata['root_json']['suite_sha256']==inputs['root_suite']['sha256'])
    for channel in ('kappa0', 'kappa1'):
        meta = metadata[channel+'_json']
        checks[channel+'_arrays_hash'] = meta['curved_benchmark']['arrays_sha256']==inputs[channel+'_npz']['sha256']
        checks[channel+'_source_hash'] = meta['source_sha256']==inputs[channel+'_source']['sha256']
        checks[channel+'_producer_checks'] = all(meta['curved_benchmark']['checks'].values())
    checks['root_producer_checks'] = metadata['root_json']['all_checks_pass']
    root_data = np.load(files['root_npz'])
    results = {}
    for kappa in (0, 1):
        data = np.load(files[f'kappa{kappa}_npz'])
        result = compare_channel(root_data, data, kappa)
        results[f'kappa{kappa}'] = result
        limit = 2e-6 if kappa else 8e-6
        checks[f'kappa{kappa}_spinor_agreement'] = result['profiles']['max_spinor_L2']<limit
        checks[f'kappa{kappa}_density_agreement'] = result['profiles']['max_density_L1']<limit
        checks[f'kappa{kappa}_current_agreement'] = result['profiles']['max_current_L1']<2*limit
        checks[f'kappa{kappa}_norm_agreement'] = result['max_norm_difference']<limit
        checks[f'kappa{kappa}_absorption_agreement'] = result['max_absorbed_difference']<limit
        checks[f'kappa{kappa}_radial_agreement'] = result['radial_quantiles']['max_absolute']<2e-5
        checks[f'kappa{kappa}_finite_mask_agreement'] = result['radial_quantiles']['unmatched_finite_count']==0
        checks[f'kappa{kappa}_stored_field_consistency'] = max(result['stored_DG_density_error'],
                result['stored_DG_current_error'], result['root_profile_norm_reconstruction_error'])<2e-13
    checks['kappa1_angular_agreement'] = results['kappa1']['angular_quantiles']['max_absolute']<5e-5
    checks['kappa1_direct_radial_agreement'] = results['kappa1']['direct_radial_against_DG']['max_absolute']<5e-5
    checks['kappa1_direct_angular_agreement'] = results['kappa1']['direct_angular_against_DG']['max_absolute']<5e-5
    output = ROOT/'work'/f'massive_independent_comparison_{args.output_tag}.json'
    assert not output.exists(), 'Use a fresh output tag; archived comparisons are immutable.'
    payload = dict(schema='independent-massive-pg-comparison-v1',
                   source_sha256=sha(__file__), inputs=inputs,
                   shared_grid='Exact common r points, profile times 0,2,...14; trajectory times 0,.02,...14',
                   methods='Characteristic transport plus Strang rotation versus unsplit SBP/DG sparse exponential',
                   results=results, checks={key:bool(value) for key,value in checks.items()},
                   check_count=len(checks), all_checks_pass=bool(all(checks.values())))
    output.write_text(json.dumps(payload, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(output=str(output),check_count=len(checks),
                         all_checks_pass=payload['all_checks_pass'],results=results),indent=2))
    assert payload['all_checks_pass'], {key:value for key,value in checks.items() if not value}


if __name__ == '__main__':
    main()
