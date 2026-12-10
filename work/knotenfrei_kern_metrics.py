"""Reproduzierbarer freier Gauss-Kontrollfall mit korrigierter Dichteauswertung.

Das komplexe FFT-Feld wird zwischen Zeitknoten linear interpoliert; erst
danach wird v=Im(conj(psi)*dpsi)/abs(psi)**2 berechnet. Die Bahnen folgen
diesem numerischen Feld mit RK4. Referenz: exakte Gauss-Trajektorien und
mittels erf integrierte Born-Binmassen. Histogramme bleiben auf alle Np
Startteilchen normiert. Die Dichtekennzahl ist das Mittel ueber fuenf Seeds,
die Konvergenzkennzahl das Maximum beider benachbarter dt-Distanzen.

Standardausgabe: neue *_corrected_20261017.json samt .arrays.npz. Existierende
Dateien werden nie ueberschrieben. Historische Abnahmedateien bleiben erhalten.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import platform
import sys
import time

import numpy as np


def gauss_dichte(x, sigma0, t):
    sigma_t2 = (sigma0**4 + t**2) / sigma0**2
    return np.exp(-x**2 / sigma_t2) / np.sqrt(np.pi * sigma_t2)


def gauss_binmassen(bins, sigma0, t):
    """Unbedingte analytische Wahrscheinlichkeiten jedes festen Bins."""
    width = np.sqrt((sigma0**4 + t**2) / sigma0**2)
    erf_edges = np.array([math.erf(float(edge / width)) for edge in bins])
    return 0.5 * np.diff(erf_edges)


def traj_analytisch(x0, sigma0, t):
    return x0 * np.sqrt(1.0 + (t / sigma0**2) ** 2)


def feld_loesung(Nx, Lx, sigma0):
    x = (np.arange(Nx) - Nx / 2) * (Lx / Nx)
    psi = (np.pi * sigma0**2) ** (-0.25) * np.exp(-x**2 / (2 * sigma0**2))
    return x, psi


def spektral_d1(psi, dx):
    Nx = psi.size
    k = 2 * np.pi * np.fft.fftfreq(Nx, d=dx)
    return np.fft.fftshift(np.fft.ifft(1j * k * np.fft.fft(np.fft.fftshift(psi))))


def propagiere_freies_feld(psi0, dx, dt, nt):
    Nx = psi0.size
    k = 2 * np.pi * np.fft.fftfreq(Nx, d=dx)
    phase = np.exp(-0.5j * k**2 * dt)
    psi = psi0.copy()
    speicher = [psi.copy()]
    for _ in range(nt):
        psi = np.fft.ifft(phase * np.fft.fft(psi))
        speicher.append(psi.copy())
    return speicher


def fuehrungsfeld(psi, dx):
    dpsi = spektral_d1(psi, dx)
    rho = (psi.conj() * psi).real
    num = (psi.conj() * dpsi).imag
    return num / np.maximum(rho, 1e-300)


def trajektorie(x0, speicher, dx, nt, dt, t_end):
    x = x0.copy()
    Nx = speicher[0].size
    xg = (np.arange(Nx) - Nx / 2) * dx
    min_position = float(x.min())
    max_position = float(x.max())
    outside_field_evaluations = 0

    def vel(t, pos):
        nonlocal min_position, max_position, outside_field_evaluations
        min_position = min(min_position, float(pos.min()))
        max_position = max(max_position, float(pos.max()))
        outside_field_evaluations += int(np.count_nonzero(
            (pos < xg[0]) | (pos > xg[-1])))
        i0 = min(int(t / dt), nt - 1)
        w = (t - i0 * dt) / dt
        psi = (1 - w) * speicher[i0] + w * speicher[i0 + 1]
        return np.interp(pos, xg, fuehrungsfeld(psi, dx))

    t = 0.0
    while t < t_end - 1e-12:
        h = min(dt, t_end - t)
        k1 = vel(t, x)
        k2 = vel(t + h / 2, x + h / 2 * k1)
        k3 = vel(t + h / 2, x + h / 2 * k2)
        k4 = vel(t + h, x + h * k3)
        x = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        t += h
    return x, {
        "minimum_rk_evaluation_position": min_position,
        "maximum_rk_evaluation_position": max_position,
        "outside_field_interpolation_evaluations": outside_field_evaluations,
    }


def dichte_histogramm(xend, bins):
    counts, edges = np.histogram(xend, bins=bins)
    probability = counts.astype(float) / xend.size
    outside = int(xend.size - counts.sum())
    return counts, probability, {
        "inside_count": int(counts.sum()),
        "outside_count": outside,
        "outside_probability_empirical": float(outside / xend.size),
        "inside_probability_empirical": float(probability.sum()),
    }


def rel_l2(a, b):
    return float(np.sqrt(np.sum((a - b) ** 2)) / np.sqrt(np.sum(b**2)))


def konfiguration(Nx, Lx, sigma0, t_end, dt, Np, NBins, xlo, xhi, seed):
    dx = Lx / Nx
    rng = np.random.default_rng(seed)
    # Dichtegewichtete Startpunkte aus der Born-Anfangsdichte (analytisch).
    x0 = rng.normal(0.0, sigma0 / np.sqrt(2.0), size=Np)
    _, psi0 = feld_loesung(Nx, Lx, sigma0)
    nt = int(round(t_end / dt))
    speicher = propagiere_freies_feld(psi0, dx, dt, nt)
    if not np.isclose(nt * dt, t_end, rtol=0, atol=1e-12):
        raise ValueError("t_end must be an integer multiple of dt")
    xend, trajectory_diagnostics = trajektorie(x0, speicher, dx, nt, dt, t_end)
    xan = traj_analytisch(x0, sigma0, t_end)
    bins = np.linspace(xlo, xhi, NBins + 1)
    counts, rho_hist, histogram_diagnostics = dichte_histogramm(xend, bins)
    ref_hist = gauss_binmassen(bins, sigma0, t_end)
    # Trajektorie relativ in L2 ueber die Teilchen.
    traj_acc = rel_l2(xend, xan)
    # Gleiche Binbreiten: relativer L2-Massenfehler = relativer L2-Dichtefehler.
    dens_acc = rel_l2(rho_hist, ref_hist)
    if not np.all(np.isfinite(xend)):
        raise FloatingPointError("Nonfinite particle position")
    return {
        "x0": x0, "xend": xend, "xanalytic": xan,
        "bin_edges": bins, "histogram_counts": counts,
        "histogram_probability": rho_hist, "reference_probability": ref_hist,
        "traj_accuracy_rel_l2": traj_acc, "density_accuracy_rel_l2": dens_acc,
        "diagnostics": {
            **trajectory_diagnostics, **histogram_diagnostics,
            "inside_probability_analytic": float(ref_hist.sum()),
            "outside_probability_analytic": float(1.0 - ref_hist.sum()),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).with_name(
        "knotenfrei_kern_metrics_corrected_20261017.json"))
    args = parser.parse_args()
    output_path = args.out.resolve()
    arrays_path = output_path.with_suffix(".arrays.npz")
    for path in (output_path, arrays_path):
        if path.exists():
            parser.error(f"Refusing to overwrite existing output: {path}")
    if not output_path.parent.is_dir():
        parser.error(f"Output directory does not exist: {output_path.parent}")
    started_utc = datetime.now(timezone.utc).isoformat()
    started_clock = time.perf_counter()
    sigma0, t_end, NBins, xlo, xhi, Np = 1.0, 1.0, 60, -8.0, 8.0, 40000
    Lx = 40.0
    Nx = 4096
    dt_stufen = [0.02, 0.01, 0.005]

    # Konvergenz-Loesungsdistanz der Trajektorie: gleicher Seed, nur dt.
    run_by_dt = {}
    for dt in dt_stufen:
        print(f"Running dt={dt}, seed=1", flush=True)
        run_by_dt[dt] = konfiguration(Nx, Lx, sigma0, t_end, dt, Np,
                                     NBins, xlo, xhi, seed=1)
    conv_a = rel_l2(run_by_dt[0.02]["xend"], run_by_dt[0.01]["xend"])
    conv_b = rel_l2(run_by_dt[0.01]["xend"], run_by_dt[0.005]["xend"])
    traj_convergence = max(conv_a, conv_b)

    # Genauigkeit der feinsten Stufe (dt=0.005).
    traj_acc = run_by_dt[0.005]["traj_accuracy_rel_l2"]

    # Seed-Streuung der Dichte-Genauigkeit (dt=0.005, Nx=4096, 5 Seeds).
    seeds = [1, 2, 3, 4, 5]
    run_by_seed = {1: run_by_dt[0.005]}
    for s in seeds:
        if s == 1:
            continue  # This exact run was already executed above.
        print(f"Running dt=0.005, seed={s}", flush=True)
        run_by_seed[s] = konfiguration(Nx, Lx, sigma0, t_end, 0.005, Np,
                                      NBins, xlo, xhi, seed=s)
    dens_seed = np.array([run_by_seed[s]["density_accuracy_rel_l2"] for s in seeds])
    traj_acc_seed = [run_by_seed[s]["traj_accuracy_rel_l2"] for s in seeds]
    reference = run_by_seed[1]["reference_probability"]
    reference_sum_sq = float(np.sum(reference**2))
    expected_rel_l2_squared = float(
        (reference.sum() - reference_sum_sq) / (Np * reference_sum_sq))
    arrays = {
        "seeds": np.asarray(seeds), "dt_stufen": np.asarray(dt_stufen),
        "bin_edges": run_by_seed[1]["bin_edges"],
        "reference_probability": reference,
        "x0_per_seed": np.stack([run_by_seed[s]["x0"] for s in seeds]),
        "xend_per_seed": np.stack([run_by_seed[s]["xend"] for s in seeds]),
        "xanalytic_per_seed": np.stack([run_by_seed[s]["xanalytic"] for s in seeds]),
        "histogram_counts_per_seed": np.stack([
            run_by_seed[s]["histogram_counts"] for s in seeds]),
        "histogram_probability_per_seed": np.stack([
            run_by_seed[s]["histogram_probability"] for s in seeds]),
        "xend_per_dt_seed1": np.stack([run_by_dt[d]["xend"] for d in dt_stufen]),
    }
    with arrays_path.open("xb") as handle:
        np.savez_compressed(handle, **arrays)

    out = {
        "schema_version": "corrected_20261017",
        "observable": "bohm_pipeline_knotenfreier_kern_feld_trajektorie_borndichte",
        "reference": "geschlossene analytische Loesung freies Gauss-Paket p0=0: "
                     "Feld, Trajektorie x(t)=x0*sqrt(1+(t/sigma0^2)^2), "
                     "Born-Dichte N(0,sigma(t)^2/2)",
        "config": {
            "Nx": Nx, "Lx": Lx, "sigma0": sigma0, "t_end": t_end,
            "NBins": NBins, "xlo": xlo, "xhi": xhi, "Np": Np,
            "dt_stufen": dt_stufen, "seeds": seeds,
        },
        "metrics": {
            "traj_accuracy_rel_l2": float(traj_acc),
            "density_accuracy_rel_l2": float(dens_seed.mean()),
            "traj_convergence_solution_distance": float(traj_convergence),
            "density_uncertainty_seed_std": float(dens_seed.std(ddof=1)),
        },
        "detail": {
            "traj_convergence_002_vs_001": float(conv_a),
            "traj_convergence_001_vs_0005": float(conv_b),
            "traj_convergence_aggregation": "maximum_of_two_adjacent_dt_distances",
            "traj_convergence_observed_order": float(np.log2(conv_a / conv_b)),
            "density_accuracy_aggregation": "arithmetic_mean_over_five_seeds",
            "density_acc_per_seed": [float(v) for v in dens_seed],
            "traj_acc_per_seed": [float(v) for v in traj_acc_seed],
            "ideal_iid_histogram_expected_rel_l2_squared": expected_rel_l2_squared,
            "ideal_iid_histogram_rms_rel_l2": float(np.sqrt(expected_rel_l2_squared)),
            "noise_reference_interpretation": "Expected squared error for exact iid "
                "Born samples and fixed integrated bin masses; not an acceptance bound.",
        },
        "method": {
            "temporal_interpolation": "linear_interpolation_of_complex_psi_then_current_ratio",
            "spatial_interpolation": "linear_interpolation_of_velocity",
            "trajectory_integration": "RK4",
            "field_propagation": "exact_discrete_free_Fourier_propagator_periodic_domain",
            "histogram_normalization": "counts_divided_by_total_Np_no_conditioning",
            "reference_bins": "exact_Gaussian_CDF_differences_using_math_erf",
            "actual_unique_pipeline_runs": 7,
        },
        "diagnostics": {
            "per_dt_seed1": {str(d): run_by_dt[d]["diagnostics"] for d in dt_stufen},
            "per_seed_finest_dt": {str(s): run_by_seed[s]["diagnostics"] for s in seeds},
        },
        "provenance": {
            "script": str(Path(__file__).resolve()),
            "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "arrays_file": arrays_path.name,
            "arrays_sha256": hashlib.sha256(arrays_path.read_bytes()).hexdigest(),
            "python_version": sys.version,
            "python_executable": sys.executable,
            "numpy_version": np.__version__,
            "platform": platform.platform(),
            "started_utc": started_utc,
            "completed_utc": datetime.now(timezone.utc).isoformat(),
            "elapsed_seconds": time.perf_counter() - started_clock,
        },
    }
    with output_path.open("x", encoding="utf-8") as f:
        json.dump(out, f, indent=2, allow_nan=False)
        f.write("\n")
    print(json.dumps({"output": str(output_path), "metrics": out["metrics"],
                      "observed_order": out["detail"]["traj_convergence_observed_order"],
                      "elapsed_seconds": out["provenance"]["elapsed_seconds"]}, indent=2))


if __name__ == "__main__":
    main()
