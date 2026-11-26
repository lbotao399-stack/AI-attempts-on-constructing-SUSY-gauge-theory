"""Physical Wilson--Majorana contractions from the Hermitian even-site Schur matrix."""

from itertools import product
import numpy as np
from hermitian import factor_solve
from wilson_gauge import adjoint, curvature, PLANES


def spin():
    pauli = (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]))
    zero = np.zeros((2, 2))
    g = [np.diag([1, 1, -1, -1]).astype(complex)]
    g.extend(np.block([[zero, 1j * p], [-1j * p, zero]]) for p in pauli)
    return np.array(g)


GAMMA = spin()
G5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]
BIVECTOR = np.array([GAMMA[i] @ GAMMA[j] for i, j in PLANES])
PROJECTORS = np.array([(np.eye(4) - sgn * g) / 2 for g in GAMMA for sgn in (1, -1)])


def shifts(u, geo):
    coords, forward, backward = geo
    n = int(coords[:, 0].max()) + 1
    r = adjoint(u)
    walk = []
    rot = []
    for axis in range(4):
        plus = r[:, axis].copy()
        if axis == 0:
            plus[coords[:, 0] == n - 1] *= -1
        minus = plus[backward[:, axis]].transpose(0, 2, 1)
        walk.extend((forward[:, axis], backward[:, axis]))
        rot.extend((plus, minus))
    return np.asarray(walk), np.asarray(rot)


def hop(v, walk, rot):
    out = np.zeros_like(v)
    for p, nei, r in zip(PROJECTORS, walk, rot):
        out -= np.einsum("st,xij,xtjb->xsib", p, r, v[nei], optimize=True)
    return out


def form(geo, walk, rot, m):
    coords = geo[0]
    even = np.flatnonzero(coords.sum(axis=1) % 2 == 0)
    label = np.full(len(coords), -1, dtype=int)
    label[even] = np.arange(len(even))
    n = len(even)
    h = np.zeros((12 * n, 12 * n), dtype=complex, order="F")
    blocks = h.T.reshape(n, 12, n, 12).transpose(2, 3, 0, 1)
    idx = label[even]
    blocks[idx, :, idx, :] = (4 + m) ** 2 * np.kron(G5, np.eye(3))
    for i, j in product(range(8), repeat=2):
        if j == (i ^ 1):
            continue
        middle = walk[i, even]
        end = label[walk[j, middle]]
        r = rot[i, even] @ rot[j, middle]
        block = np.einsum("st,xij->xsitj", G5 @ PROJECTORS[i] @ PROJECTORS[j], r)
        blocks[idx, :, end, :] -= block.reshape(n, 12, 12)
    return h, even


def sink_rows(field):
    allchi = np.einsum("xpi,pab->xaib", field, BIVECTOR)
    mix = np.einsum("xpi,pab->xaib", field[:, :3], GAMMA[1:])
    sup = np.einsum("xaib,bc->xaic", allchi, GAMMA[0])
    return allchi, mix, sup


def projections(field, prop, geo, origin=0):
    # Source gamma(F)^T C = -C gamma(F), on both the electric and magnetic planes.
    n = 1 + geo[0][:, 0].max()
    source = np.einsum("pi,pab->iab", field[origin, :3], BIVECTOR[:3])
    magnetic = np.einsum("pi,pab->iab", field[origin, 3:], BIVECTOR[3:])
    p = prop.reshape(len(field), 4, 3, 4, 3)
    date = geo[0][:, 0]
    t = n // 3
    channels = np.zeros((3, 3, 2), complex)
    for k, row in enumerate(sink_rows(field)):
        times = ((t, 1),) if k == 0 else ((t + 1, 0.5), (t - 1, -0.5))
        for time, weight in times:
            sl = date == time
            at = np.einsum("xaib,xbidj->adj", row[sl], p[sl], optimize=True)
            for j, o in enumerate((source, magnetic, source + magnetic)):
                corr = -np.einsum("adj,jdb->ab", at, o)
                channels[j, k] += weight * np.array([np.trace(corr), np.trace(GAMMA[0] @ corr)])
    if np.max(abs(channels.imag)) > 2e-9 * max(1, np.max(abs(channels.real))):
        raise ArithmeticError("Complex Ward projections")
    return channels.real


def measure(u, geo, m, origins=(0,)):
    if not len(origins) or len(set(origins)) != len(origins):
        raise ValueError("Expected distinct source origins")
    walk, rot = shifts(u, geo)
    h, even = form(geo, walk, rot, m)
    rhs = np.zeros((len(h), 12 * len(origins)), order="F", dtype=complex)
    for i, origin in enumerate(origins):
        site = np.flatnonzero(even == origin)
        if len(site) != 1 or geo[0][origin, 0] != 0:
            raise ValueError("Source must be even and at time zero")
        start = 12 * site[0]
        rhs[start:start+12, 12*i:12*(i+1)] = np.kron(G5, np.eye(3))
    inverse, negative, logdet, pivot = factor_solve(h, rhs)
    offset = negative - 6 * len(even)
    if offset % 2:
        raise ArithmeticError("Unpaired negative inertia")
    odd = geo[0].sum(axis=1) % 2 == 1
    field, energy = curvature(u, geo)
    residual = 0.0
    channels = np.zeros((3, 3, 2))
    for i, origin in enumerate(origins):
        prop = np.zeros((len(u), 4, 3, 12), complex)
        prop[even] = inverse[:, 12*i:12*(i+1)].reshape(-1, 4, 3, 12)
        prop[odd] = -hop(prop, walk, rot)[odd]
        prop[even] *= 4 + m
        error = (4 + m) * prop + hop(prop, walk, rot)
        error[origin] -= np.eye(12).reshape(4, 3, 12)
        current = float(np.linalg.norm(error.reshape(-1, 12), axis=0).max())
        if not np.isfinite(current) or current > 1e-8:
            raise ArithmeticError("Point-source residual " + str(current))
        residual = max(residual, current)
        channels += projections(field, prop, geo, origin)
    return {
        "m": m,
        "sign": 1 if (offset // 2) % 2 == 0 else -1,
        "log_abs_pf": logdet / 2,
        "negative_even_inertia": negative,
        "minimum_abs_pivot": pivot,
        "source_residual": residual,
        "plaquette_price": energy / (6 * len(u)),
        "channels": (channels / len(origins)).tolist(),
    }
