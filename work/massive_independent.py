"""Independent DG solver for massive PG-Dirac radial equations.

The spatial operator uses a diagonal-norm SBP/DG split form and upwind
interface fluxes.  Time evolution is a sparse matrix exponential, without
transport splitting.  This is a fixed-background test equation, not a 3+1
Dirac reduction or a gravitational backreaction calculation when kappa=0.
For nonzero integer kappa, the additional -kappa/r*sigma_2 potential is the
separated 3+1 angular-sector term in the chirally rotated radial basis.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import time

import numpy as np
from numpy.polynomial.legendre import Legendre
from scipy.integrate import cumulative_simpson
from scipy.interpolate import PchipInterpolator
from scipy.special import beta
from scipy.sparse import block_diag, bmat, diags, lil_matrix
from scipy.sparse.linalg import expm_multiply

ROOT = Path(__file__).resolve().parents[1]


def lobatto(degree: int):
    p = Legendre.basis(degree)
    x = np.r_[-1., np.real_if_close(p.deriv().roots()).real, 1.]
    w = 2. / (degree * (degree + 1) * p(x)**2)
    bary = np.array([1. / np.prod(x[i] - np.delete(x, i))
                     for i in range(len(x))])
    d = np.zeros((len(x), len(x)))
    for i in range(len(x)):
        for j in range(len(x)):
            if i != j:
                d[i, j] = bary[j] / bary[i] / (x[i] - x[j])
        d[i, i] = -d[i].sum()
    sbp = np.diag(w) @ d + d.T @ np.diag(w)
    boundary = np.zeros_like(sbp)
    boundary[-1, -1], boundary[0, 0] = 1., -1.
    assert np.max(np.abs(sbp-boundary)) < 2e-12
    return x, w, d, bary


class DiracDG:
    def __init__(self, left=.4, right=24., cells=240, degree=5,
                 mass=1., bh_mass=1., periodic=False, kappa=0):
        self.left, self.right = float(left), float(right)
        self.cells, self.degree = cells, degree
        self.mass, self.bh_mass = mass, bh_mass
        self.kappa = kappa
        self.periodic = periodic
        self.xi, self.w, self.d, self.bary = lobatto(degree)
        self.n = degree+1
        self.h = (right-left)/cells
        centers = left + (np.arange(cells)+.5)*self.h
        self.r = centers[:, None] + .5*self.h*self.xi[None, :]
        self.weights = np.broadcast_to(.5*self.h*self.w,
                                       self.r.shape).copy()
        self.dim = self.r.size
        self.v = np.sqrt(2*bh_mass/self.r) if bh_mass else np.zeros_like(self.r)
        transport = [self.transport(s-self.v) for s in (1., -1.)]
        angular = kappa/self.r.reshape(-1) if kappa else np.zeros(self.dim)
        upper_rotation = diags(-1j*mass+angular)
        lower_rotation = diags(-1j*mass-angular)
        self.operator = bmat([[transport[0], upper_rotation],
                              [lower_rotation, transport[1]]], format='csr')
        self.trace = self.operator.diagonal().sum()

    def transport(self, velocity):
        blocks = []
        for a in velocity:
            d = 2/self.h*self.d
            blocks.append(-.5*(d*a[None, :] + a[:, None]*d))
        op = block_diag(blocks, format='lil')
        for c in range(self.cells):
            for side, node, sign in ((-1, 0, -1), (1, self.n-1, 1)):
                row = c*self.n+node
                a = velocity[c, node]
                # Strong-form SAT: -W^{-1} B (f_star - a*u).
                multiplier = -sign*2/(self.h*self.w[node])
                op[row, row] += -multiplier*a
                upwind_cell = c if a*sign >= 0 else c+side
                upwind_node = node if upwind_cell == c else self.n-1-node
                if self.periodic:
                    upwind_cell %= self.cells
                if 0 <= upwind_cell < self.cells:
                    op[row, upwind_cell*self.n+upwind_node] += multiplier*a
                # At an inflow external boundary, f_star=0.
        return op.tocsr()

    def evolve(self, initial, times):
        times = np.asarray(times, float)
        if len(times) < 2 or not np.allclose(np.diff(times), np.diff(times)[0]):
            raise ValueError('Uniform output times required')
        result = expm_multiply(self.operator, np.asarray(initial).reshape(-1),
                               start=float(times[0]), stop=float(times[-1]),
                               num=len(times), endpoint=True, traceA=self.trace)
        return result.reshape(len(times), 2, self.cells, self.n)

    def norm(self, state):
        return np.sum(abs(state)**2 * self.weights, axis=(-1, -2, -3))

    def dissipation(self, state):
        """Return physical outflow, internal jump loss, weak inflow penalty."""
        outflow = np.zeros(state.shape[:-3])
        inflow = np.zeros_like(outflow)
        interior = np.zeros_like(outflow)
        for s, sign in enumerate((1., -1.)):
            a = sign-self.v
            u = state[..., s, :, :]
            jumps = u[..., :-1, -1]-u[..., 1:, 0]
            interior += np.sum(abs(a[:-1, -1])*abs(jumps)**2, axis=-1)
            if self.periodic:
                interior += abs(a[-1, -1])*abs(u[..., -1, -1]-u[..., 0, 0])**2
            else:
                for c, n, normal in ((0, 0, -1), (-1, -1, 1)):
                    rate = normal*a[c, n]*abs(u[..., c, n])**2
                    if normal*a[c, n] >= 0:
                        outflow += rate
                    else:
                        inflow -= rate
        return outflow, interior, inflow

    def generator_balance(self, state):
        u = np.asarray(state).reshape(2, self.cells, self.n)
        du = (self.operator @ u.reshape(-1)).reshape(u.shape)
        norm_rate = 2*np.real(np.sum(np.conj(u)*du*self.weights))
        rates = self.dissipation(u)
        return float(norm_rate + sum(rates))

    def sample(self, state, radii):
        radii = np.asarray(radii)
        indices = np.clip(((radii-self.left)/self.h).astype(int), 0, self.cells-1)
        local = 2*(radii-(self.left+(indices+.5)*self.h))/self.h
        diff = local[:, None]-self.xi[None, :]
        exact = abs(diff) < 1e-13
        safe = np.where(exact, 1., diff)
        matrix = self.bary[None, :]/safe
        matrix /= matrix.sum(axis=1, keepdims=True)
        for i in np.nonzero(exact.any(axis=1))[0]:
            matrix[i] = exact[i].astype(float)
        values = state[..., :, indices, :]
        return np.sum(values*matrix, axis=-1)


def flat_packet(r, time_value, mass=.7, length=32., center=15.):
    """Exact periodic Fourier superposition, both energy signs retained."""
    numbers = np.arange(-60, 61)
    k = 2*np.pi*numbers/length
    coeff = np.exp(-.5*((k+1.1)*1.2)**2)
    coeff /= np.sqrt(length*np.sum(coeff**2))
    energy = np.sqrt(k*k+mass*mass)
    c, s = np.cos(energy*time_value), np.sin(energy*time_value)/energy
    # Initial spinor (0, 1), H=k sigma_3 + mass sigma_1.
    spin = np.stack([-1j*mass*s, c+1j*k*s])
    waves = np.exp(1j*k[:, None]*(np.asarray(r).reshape(-1)[None, :]-center))
    result = (spin*coeff[None, :])@waves
    return result.reshape((2,)+np.shape(r))


def run_flat():
    records = []
    for cells in (40, 80, 160):
        solver = DiracDG(0., 32., cells, 5, .7, 0., True)
        initial = flat_packet(solver.r, 0.)
        t0 = time.perf_counter()
        state = solver.evolve(initial, np.linspace(0., 6., 7))
        exact = flat_packet(solver.r, 6.)
        error = np.sqrt(np.sum(abs(state[-1]-exact)**2*solver.weights))
        balance = solver.generator_balance(state[-1])
        record = dict(cells=cells, degree=solver.degree, l2_error=float(error),
                      norm_initial=float(solver.norm(initial)),
                      norm_final=float(solver.norm(state[-1])),
                      generator_balance=balance,
                      seconds=time.perf_counter()-t0)
        records.append(record)
        print(json.dumps(record), flush=True)
    assert records[-1]['l2_error'] < 2e-7
    assert all(abs(x['generator_balance']) < 1e-11 for x in records)
    return records


def compact_packet(r, center, halfwidth, momentum, upper=0., lower=1.):
    """C-infinity compact envelope; normalization uses the actual DG norm."""
    z = (np.asarray(r)-center)/halfwidth
    envelope = np.zeros_like(z)
    inside = abs(z) < 1
    envelope[inside] = np.exp(-1/(1-z[inside]**2))
    field = envelope*np.exp(1j*momentum*(np.asarray(r)-center))
    return np.stack([upper*field, lower*field])


def specified_packet(r, mass=1., momentum=-2., center=12., width=3.):
    """The prescribed C^3 compact polynomial packet, L2 norm exactly one.

    The envelope (1-z^2)^4, zero outside, is C^3, not C-infinity.
    Its spinor has positive flat local energy at the carrier momentum; no
    global Killing-positive-frequency assertion is made.
    """
    z = (np.asarray(r)-center)/width
    envelope = np.where(abs(z)<1, np.maximum(1-z*z, 0.)**4, 0.)
    envelope /= np.sqrt(width*beta(.5, 9.))
    energy = np.hypot(momentum, mass)
    chi = np.sqrt([(energy+momentum)/(2*energy),
                   (energy-momentum)/(2*energy)])
    field = envelope*np.exp(1j*momentum*(np.asarray(r)-center))
    return chi[:, None, None]*field[None, ...]


def run_curved(tag, kappa=0):
    """Independent fixed Schwarzschild-background DG convergence run."""
    output_times = np.arange(0., 14.01, 2.)
    radii = np.linspace(.5, 40., 7901)
    labels = np.array([.1, .25, .5, .75, .9])
    arrays = dict(radii=radii, output_times=output_times, labels=labels)
    records = []
    previous = None
    for cells in ((160, 320, 640) if kappa == 0 else (320, 640)):
        solver = DiracDG(.5, 40., cells, 5, 1., 1., kappa=kappa)
        times = np.linspace(0., 14., 1401 if cells == 640 else 701)
        initial = specified_packet(solver.r)
        t0 = time.perf_counter()
        states = solver.evolve(initial, times)
        norms = solver.norm(states)
        outflow, jumps, inflow = solver.dissipation(states)
        absorption_rate = np.sum((solver.v[0, 0]-np.array([1., -1.]))
                                 *abs(states[:, :, 0, 0])**2, axis=1)
        loss = cumulative_simpson(absorption_rate, x=times, initial=0.)
        jump_integral = cumulative_simpson(jumps, x=times, initial=0.)
        inflow_integral = cumulative_simpson(inflow, x=times, initial=0.)
        outflow_integral = cumulative_simpson(outflow, x=times, initial=0.)
        indices = np.rint(output_times/(times[1]-times[0])).astype(int)
        samples = solver.sample(states[indices], radii)
        density = np.sum(abs(samples)**2, axis=1)
        v = np.sqrt(2./radii)
        current = ((1-v)*abs(samples[:, 0])**2
                   +(-1-v)*abs(samples[:, 1])**2)
        cdf = cumulative_simpson(density, x=radii, axis=-1, initial=0.)
        quantiles = np.full((len(times), len(labels)), np.nan)
        quantile_velocity = np.full_like(quantiles, np.nan)
        angular_velocity = np.full_like(quantiles, np.nan)
        horizon_cdf = np.empty(len(times))
        # Quantiles include physical absorption through the inner cutoff.
        # Small DG jump losses are monitored separately, not called physics.
        for it in range(len(times)):
            psi = solver.sample(states[it], radii)
            rho = np.sum(abs(psi)**2, axis=0)
            cumulative = cumulative_simpson(rho, x=radii, initial=0.)
            horizon_cdf[it] = np.interp(2., radii, cumulative)
            targets = labels-loss[it]
            alive = (targets>0) & (targets<cumulative[-1])
            unique = np.r_[True, np.diff(cumulative)>1e-15]
            quantiles[it, alive] = PchipInterpolator(cumulative[unique],
                radii[unique])(targets[alive])
            if np.any(alive):
                rr = quantiles[it, alive]
                qq = solver.sample(states[it], rr)
                flow = np.array([1., -1.])[:, None]-np.sqrt(2./rr)
                quantile_velocity[it, alive] = np.sum(flow*abs(qq)**2, axis=0)/np.sum(abs(qq)**2, axis=0)
                if kappa == 1:
                    # kappa=1, m_j=1/2 sector in the specified angular basis.
                    angular_velocity[it, alive] = -2*np.imag(np.conj(qq[0])*qq[1])/(rr*np.sum(abs(qq)**2, axis=0))
                else:
                    angular_velocity[it, alive] = 0.
        horizon_labels = horizon_cdf+loss
        good_horizon = (horizon_labels>1e-6)&(horizon_labels<1-1e-6)
        horizon_crossings = PchipInterpolator(horizon_labels[good_horizon],
                                              times[good_horizon])(labels)
        # No extrapolation beyond this run: report an absent crossing as None.
        good_loss = (loss>1e-6)&(loss<1-1e-6)
        inverse_loss = PchipInterpolator(loss[good_loss], times[good_loss])
        cutoff_crossings = [float(inverse_loss(label))
                            if loss[-1]>=label else None for label in labels]
        path_derivative = (quantiles[:-4]-8*quantiles[1:-3]
                           +8*quantiles[3:-1]-quantiles[4:])/(12*(times[1]-times[0]))
        guidance_error = np.abs(path_derivative-quantile_velocity[2:-2])
        guidance_max = float(np.nanmax(guidance_error))
        local_speed_squared = (quantile_velocity+np.sqrt(2./quantiles))**2
        if kappa == 1:
            local_speed_squared += (quantiles*angular_velocity)**2
        causal_max = float(np.nanmax(local_speed_squared))
        angles = np.full_like(quantiles, np.nan)
        for il in range(len(labels)):
            alive = np.isfinite(angular_velocity[:, il])
            angles[alive, il] = cumulative_simpson(angular_velocity[alive, il],
                                                   x=times[alive], initial=0.)
        reference_error = None
        if previous is not None:
            reference_error = float(np.max(np.sqrt(np.trapezoid(
                np.sum(abs(samples-previous)**2, axis=1), radii, axis=-1))))
        previous = samples
        tag_name = f'c{cells}'
        arrays.update({f'{tag_name}_nodes':solver.r,
                       f'{tag_name}_states':states[indices],
                       f'{tag_name}_psi':samples,
                       f'{tag_name}_density':density,
                       f'{tag_name}_current':current,
                       f'{tag_name}_cdf':cdf,
                       f'{tag_name}_times':times,
                       f'{tag_name}_norms':norms,
                       f'{tag_name}_inner_loss':loss,
                       f'{tag_name}_outflow_rate':outflow,
                       f'{tag_name}_jump_rate':jumps,
                       f'{tag_name}_inflow_penalty_rate':inflow,
                       f'{tag_name}_quantiles':quantiles,
                       f'{tag_name}_quantile_velocities':quantile_velocity,
                       f'{tag_name}_angular_velocities':angular_velocity,
                       f'{tag_name}_azimuthal_angles':angles,
                       f'{tag_name}_equatorial_local_speed_squared':local_speed_squared,
                       f'{tag_name}_guidance_residual':guidance_error})
        record = dict(cells=cells, degree=solver.degree,
                      norm_initial=float(norms[0]), norm_final=float(norms[-1]),
                      inner_absorption=float(loss[-1]),
                      integrated_jump_dissipation=float(jump_integral[-1]),
                      integrated_inflow_penalty=float(inflow_integral[-1]),
                      norm_balance_max=float(np.max(abs(norms-norms[0]
                                        +outflow_integral+jump_integral+inflow_integral))),
                      generator_balance_max=max(abs(solver.generator_balance(
                          states[i])) for i in indices),
                      previous_level_l2_error=reference_error,
                      sample_norm_error=float(np.max(abs(cdf[:, -1]-norms[indices]))),
                      quantile_guidance_max=guidance_max,
                      local_speed_squared_max=causal_max,
                      horizon_crossings=horizon_crossings.tolist(),
                      cutoff_crossings=cutoff_crossings,
                      azimuths_at_last_alive=[float(angles[np.flatnonzero(np.isfinite(angles[:, il]))[-1], il])
                                             for il in range(len(labels))],
                      seconds=time.perf_counter()-t0)
        records.append(record)
        print(json.dumps(record), flush=True)
    npz_path = ROOT/'work'/f'massive_independent_{tag}.npz'
    np.savez_compressed(npz_path, **arrays)
    checks = {
        'curved_refinement_l2':records[-1]['previous_level_l2_error']<1e-5,
        'curved_norm_flux_balance':records[-1]['norm_balance_max']<2e-7,
        'curved_sbp_generator_balance':all(x['generator_balance_max']<1e-11 for x in records),
        'curved_numerical_dissipation':records[-1]['integrated_jump_dissipation']<1e-7,
        'curved_profile_quadrature':records[-1]['sample_norm_error']<2e-7,
        'curved_remote_boundary':records[-1]['integrated_inflow_penalty']<1e-12,
        'curved_initial_normalization':all(abs(x['norm_initial']-1)<1e-8 for x in records),
        'curved_quantile_guidance':records[-1]['quantile_guidance_max']<2e-4,
        'curved_local_causality':records[-1]['local_speed_squared_max']<=1+1e-12,
    }
    return dict(parameters=dict(bh_mass=1., particle_mass=1., momentum=-2.,
                                angular_kappa=kappa,
                                center=12., width=3., inner_cutoff=.5,
                                outer_cutoff=40., final_time=14.),
                refinements=records, checks=checks,
                arrays_file=str(npz_path.relative_to(ROOT)),
                arrays_sha256=hashlib.sha256(npz_path.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tag', default='flat_review')
    parser.add_argument('--curved', action='store_true')
    parser.add_argument('--kappa', type=int, default=0)
    args = parser.parse_args()
    records = run_flat()
    payload = dict(method='Degree-5 SBP/DG upwind with sparse matrix exponential',
                   model=('Massive 1+1 Dirac, independently discretized' if args.kappa==0
                          else f'Massive 3+1 separated Dirac radial sector, kappa={args.kappa}'),
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   flat_benchmark=records)
    if args.curved:
        payload['curved_benchmark'] = run_curved(args.tag, args.kappa)
    path = ROOT/'work'/f'massive_independent_{args.tag}.json'
    path.write_text(json.dumps(payload, indent=2)+'\n', encoding='utf-8')
    if args.curved:
        assert all(payload['curved_benchmark']['checks'].values()), payload['curved_benchmark']['checks']


if __name__ == '__main__':
    main()
