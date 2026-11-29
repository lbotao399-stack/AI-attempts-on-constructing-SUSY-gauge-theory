"""Resolve every spatial origin of the thermal Ward marks with twelve adjoint columns."""
from fractions import Fraction

import numpy as np

from hermitian import factor_solve
from ward_sample import BIVECTOR, G5, GAMMA, form, hop, shifts, sink_rows
from wilson_gauge import curvature


def measure_origins(u, geo, m):
    coordinates = geo[0]
    side = int(coordinates[:, 0].max()) + 1
    diagonal = 4 + m
    if side % 2 or diagonal == 0:
        raise ValueError("The parity solve requires an even side and a nonzero Wilson diagonal")
    dates = coordinates[:, 0]
    center = side // 3
    difference = ((dates == center + 1).astype(float) - (dates == center - 1)) / 2
    field, energy = curvature(u, geo)
    # Each of the three sink rows has four free spin labels. Keep the two
    # centered-difference weights inside its row before applying D^{-dagger}.
    sinks = np.zeros((len(u), 4, 3, 3, 4), dtype=complex)
    for k, row in enumerate(sink_rows(field)):
        weights = (dates == center) if k == 0 else difference
        sinks[:, :, :, k, :] = weights[:, None, None, None] * row.conj().transpose(0, 3, 2, 1)
    sinks = sinks.reshape(len(u), 4, 3, 12)
    source = np.einsum("st,xtib->xsib", G5, sinks)
    walk, rotations = shifts(u, geo)
    schur, even = form(geo, walk, rotations, m)
    odd = coordinates.sum(axis=1) % 2 == 1
    rhs = diagonal * source[even] - hop(source, walk, rotations)[even]
    rhs = np.asfortranarray(np.einsum("st,xtib->xsib", G5, rhs).reshape(-1, 12))
    solved, negative, logdet, pivot = factor_solve(schur, rhs)
    prop = np.zeros_like(source)
    prop[even] = solved.reshape(-1, 4, 3, 12)
    prop[odd] = (source[odd] - hop(prop, walk, rotations)[odd]) / diagonal
    # D^dagger = gamma_5 D gamma_5. Multiplication by gamma_5 is unitary.
    error = diagonal * prop + hop(prop, walk, rotations) - source
    residual = float(np.linalg.norm(error.reshape(-1, 12), axis=0).max())
    if not np.isfinite(residual) or residual > 1e-8:
        raise ArithmeticError(f"Adjoint Ward residual {residual}")
    origins = np.flatnonzero(dates == 0)
    dual = np.einsum("st,ytib->ysib", G5, prop[origins]).reshape(-1, 4, 3, 3, 4)
    channels = np.empty((len(origins), 3, 3, 2), dtype=complex)
    for probe, planes in enumerate((slice(0, 3), slice(3, 6))):
        corr = -np.einsum("ydika,ypi,pdb->ykab", dual.conj(), field[origins, planes],
                          BIVECTOR[planes], optimize=True)
        channels[:, probe, :, 0] = np.trace(corr, axis1=-2, axis2=-1)
        channels[:, probe, :, 1] = np.einsum("ab,ykba->yk", GAMMA[0], corr)
    channels[:, 2] = channels[:, 0] + channels[:, 1]
    if not np.isfinite(channels).all() or np.max(abs(channels.imag)) > 2e-9 * max(1, np.max(abs(channels.real))):
        raise ArithmeticError("Invalid origin-resolved Ward projections")
    offset = negative - 6 * len(even)
    if offset % 2:
        raise ArithmeticError("Unpaired negative inertia")
    return dict(m=m, sign=(-1)**((offset//2) % 2), log_abs_pf=logdet/2,
                negative_even_inertia=negative, minimum_abs_pivot=pivot, source_residual=residual,
                plaquette_price=energy/(6*len(u)), origins=origins, channels=channels.real)


def translated_quartets(geo):
    """Indices into the time-zero origin array, grouped by translated four-origin sets."""
    sites = geo[0][geo[0][:, 0] == 0, 1:]
    side = int(sites.max()) + 1
    if side % 2:
        raise ValueError("Expected an even periodic side")
    half = side // 2
    subgroup = half * np.array([[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]])
    indices = {tuple(site): i for i, site in enumerate(sites)}
    cosets = {tuple(sorted(indices[tuple(p)] for p in (y + subgroup) % side)) for y in sites}
    return np.array(sorted(cosets))


def orbit_envelopes(records, geo):
    """Positive envelopes in common log units, including the vacuum at each mass."""
    cosets = translated_quartets(geo)
    origins = np.flatnonzero(geo[0][:, 0] == 0)
    if not records or any(not np.array_equal(r["origins"], origins) for r in records):
        raise ValueError("Expected matched origin-resolved measurements at the requested masses")
    logs = np.array([r["log_abs_pf"] for r in records])
    local = np.stack([r["channels"] for r in records])
    if (local.shape != (len(records), len(origins), 3, 3, 2)
            or not np.isfinite(local).all() or not np.isfinite(logs).all()):
        raise ValueError("Expected finite origin-resolved Ward measurements")
    # Exact sums of the stored binary floats preserve cancellation between
    # origins and avoid overflow even when every origin has the same large mark.
    quartet_peaks = np.ones((len(records), len(cosets)))
    full_peaks = np.ones(len(records))
    for i, tensor in enumerate(local):
        for column in tensor.reshape(len(origins), -1).T:
            values = [Fraction.from_float(float(v)) for v in column]
            sums = [sum(values[j] for j in group) for group in cosets]
            peaks = [float(abs(value)/len(group)) for value, group in zip(sums, cosets, strict=True)]
            quartet_peaks[i] = np.maximum(quartet_peaks[i], peaks)
            full_peaks[i] = max(full_peaks[i], float(abs(sum(sums))/len(origins)))
    relative = logs - logs.max()
    quartet_logs = relative[:, None] + np.log(quartet_peaks)
    full_logs = relative + np.log(full_peaks)
    # Normalize by the largest actual coset envelope contribution, including
    # the vacuum. The full average cannot exceed the largest coset peak.
    log_unit = max(quartet_logs.max(), full_logs.max(), 0.)
    return dict(log_pf_reference=float(logs.max()), log_unit=float(log_unit),
                vacuum=np.exp(relative-log_unit).sum(), four=np.exp(quartet_logs-log_unit).sum(axis=0),
                full=np.exp(full_logs-log_unit).sum())
