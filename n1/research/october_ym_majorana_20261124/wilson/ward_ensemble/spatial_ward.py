"""Spatially summed, clover-contracted physical Ward sources on the original time slice."""
import numpy as np

from hermitian import factor_solve
from ward_sample import BIVECTOR, G5, GAMMA, form, hop, shifts, sink_rows
from wilson_gauge import curvature


def measure_spatial_average(u, geo, m, origins):
    coordinates = geo[0]
    source_sites = np.asarray(origins, dtype=int)
    if (source_sites.ndim != 1 or not len(source_sites)
            or len(np.unique(source_sites)) != len(source_sites)
            or np.any(source_sites < 0) or np.any(source_sites >= len(u))
            or np.any(coordinates[source_sites, 0] != 0)):
        raise ValueError("Expected distinct sites on the time-zero slice")
    side = int(coordinates[:, 0].max()) + 1
    diagonal = 4 + m
    if side % 2 or diagonal == 0:
        raise ValueError("The parity solve requires an even side and a nonzero Wilson diagonal")

    field, energy = curvature(u, geo)
    source = np.zeros((len(u), 4, 3, 8), dtype=complex)
    for offset, planes in ((0, slice(0, 3)), (4, slice(3, 6))):
        source[source_sites, :, :, offset:offset+4] = np.einsum(
            "xpi,pdb->xdib", field[source_sites, planes], BIVECTOR[planes]
        ) / len(source_sites)

    walk, rotations = shifts(u, geo)
    schur, even = form(geo, walk, rotations, m)
    odd = coordinates.sum(axis=1) % 2 == 1
    # The hopping action on even sites reads only the odd part of the source.
    rhs = diagonal * source[even] - hop(source, walk, rotations)[even]
    rhs = np.asfortranarray(np.einsum("st,xtib->xsib", G5, rhs).reshape(-1, 8))
    solution, negative, logdet, pivot = factor_solve(schur, rhs)
    offset = negative - 6 * len(even)
    if offset % 2:
        raise ArithmeticError("Unpaired negative inertia")
    prop = np.zeros_like(source)
    prop[even] = solution.reshape(-1, 4, 3, 8)
    prop[odd] = (source[odd] - hop(prop, walk, rotations)[odd]) / diagonal
    error = diagonal * prop + hop(prop, walk, rotations) - source
    residual = float(np.linalg.norm(error.reshape(-1, 8), axis=0).max())
    if not np.isfinite(residual) or residual > 1e-8:
        raise ArithmeticError(f"Spatial source residual {residual}")

    channels = np.zeros((3, 3, 2), dtype=complex)
    t = side // 3
    for channel, row in enumerate(sink_rows(field)):
        times = ((t, 1),) if channel == 0 else ((t+1, 0.5), (t-1, -0.5))
        for time, weight in times:
            selected = coordinates[:, 0] == time
            for probe, columns in enumerate((slice(0, 4), slice(4, 8))):
                corr = -np.einsum("xaib,xbid->ad", row[selected], prop[selected, :, :, columns],
                                  optimize=True)
                channels[probe, channel] += weight * np.array(
                    [np.trace(corr), np.trace(GAMMA[0] @ corr)]
                )
    channels[2] = channels[0] + channels[1]
    if np.max(abs(channels.imag)) > 2e-9 * max(1, np.max(abs(channels.real))):
        raise ArithmeticError("Complex Ward projections")
    return dict(m=m, sign=1 if (offset // 2) % 2 == 0 else -1, log_abs_pf=logdet / 2,
                negative_even_inertia=negative, minimum_abs_pivot=pivot, source_residual=residual,
                plaquette_price=energy / (6 * len(u)), channels=channels.real.tolist())
