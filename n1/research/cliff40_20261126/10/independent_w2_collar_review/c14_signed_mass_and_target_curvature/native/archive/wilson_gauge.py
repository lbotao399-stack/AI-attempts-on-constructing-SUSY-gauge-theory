"""Periodic pure SU(2) Wilson proposal in the generators -i sigma/2."""

from itertools import combinations
import numpy as np

PLANES = tuple(combinations(range(4), 2))


def mul(x, y):
    w = x[..., 0] * y[..., 0] - np.einsum("...i,...i->...", x[..., 1:], y[..., 1:])
    v = x[..., :1] * y[..., 1:] + y[..., :1] * x[..., 1:] + np.cross(x[..., 1:], y[..., 1:])
    return np.concatenate([w[..., None], v], axis=-1)


def inv(q):
    return q * np.array([1.0, -1.0, -1.0, -1.0])


def geometry(n):
    if n < 2 or n % 2:
        raise ValueError("Even lattice required by the parity reduction")
    coords = np.indices((n,) * 4).reshape(4, -1).T
    sites = np.arange(n**4).reshape((n,) * 4)
    forward = np.stack([np.roll(sites, -1, axis=j).ravel() for j in range(4)], axis=1)
    backward = np.stack([np.roll(sites, 1, axis=j).ravel() for j in range(4)], axis=1)
    return coords, forward, backward


def initial(n, rng, hot):
    u = np.zeros((n**4, 4, 4))
    u[:, :, 0] = 1.0
    if hot:
        u = rng.standard_normal(u.shape)
        u /= np.linalg.norm(u, axis=-1, keepdims=True)
    return u


def walk(u, forward, backward, x, steps):
    p = np.zeros((len(x), 4))
    p[:, 0] = 1
    for direction, sign in steps:
        if sign == 1:
            p = mul(p, u[x, direction])
            x = forward[x, direction]
        else:
            x = backward[x, direction]
            p = mul(p, inv(u[x, direction]))
    return p


def curvature(u, geo):
    coords, forward, backward = geo
    ids = np.arange(len(coords))
    fields = []
    total = 0.0
    for mu, nu in PLANES:
        steps = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
        leaves = [walk(u, forward, backward, ids, steps[i:] + steps[:i]) for i in range(4)]
        # (P-P^{-1})/8 gives v^i T_i / 2 per leaf in U = w - i v.sigma.
        fields.append(sum(p[:, 1:] for p in leaves) / 2)
        total += np.sum(1 - leaves[0][:, 0])
    return np.stack(fields, axis=1), total


def staple(u, forward, backward, sites, axis):
    result = np.zeros((len(sites), 4))
    for nu in range(4):
        if nu == axis:
            continue
        plus = forward[sites, axis]
        minus = backward[sites, nu]
        result += mul(mul(u[plus, nu], inv(u[forward[sites, nu], axis])), inv(u[sites, nu]))
        result += mul(mul(inv(u[forward[minus, axis], nu]), inv(u[minus, axis])), u[minus, nu])
    return result


def sweep(u, geo, beta, rng, fraction=1.0):
    coords, forward, backward = geo
    parity = coords.sum(axis=1) % 2
    angle = min(0.8, 1.2 / np.sqrt(beta)) if beta > 0 else 0.8
    accepted = 0
    for b in rng.permutation(8):
        mu, par = divmod(int(b), 2)
        sites = np.flatnonzero(parity == par)
        if fraction < 1:
            sites = sites[rng.random(len(sites)) < fraction]
        st = staple(u, forward, backward, sites, mu)
        dirs = rng.standard_normal((len(sites), 3))
        dirs /= np.linalg.norm(dirs, axis=-1, keepdims=True)
        dq = np.empty((len(sites), 4))
        dq[:, 0] = np.cos(angle)
        dq[:, 1:] = np.sin(angle) * dirs
        old = u[sites, mu]
        q = mul(dq, old)
        q /= np.linalg.norm(q, axis=-1, keepdims=True)
        delta = q - old
        exponent = beta * (delta[:, 0] * st[:, 0] - np.sum(delta[:, 1:] * st[:, 1:], axis=1))
        keep = np.log(rng.random(len(sites))) < exponent
        u[sites[keep], mu] = q[keep]
        accepted += np.count_nonzero(keep)
    return accepted / (4 * len(coords))


def adjoint(u):
    w, v = u[..., :1], u[..., 1:]
    x, y, z = np.moveaxis(v, -1, 0)
    cross = np.zeros(u.shape[:-1] + (3, 3))
    cross[..., 0, 1] = -z
    cross[..., 1, 0] = z
    cross[..., 0, 2] = y
    cross[..., 2, 0] = -y
    cross[..., 1, 2] = -x
    cross[..., 2, 1] = x
    return (
        (2 * w * w - 1)[..., None] * np.eye(3)
        + 2 * v[..., None] * v[..., None, :]
        + 2 * w[..., None] * cross
    )
