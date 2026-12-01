"""Replay the exact two-level Wilson action and conditional-covariance algebra."""

from fractions import Fraction
from itertools import combinations, product

import numpy as np
from scipy.special import ive


AXES = tuple(range(4))
UNIT = np.array([1.0, 0.0, 0.0, 0.0])


def mul(a, b):
    left, right = a[..., 1:], b[..., 1:]
    scalar = a[..., :1] * b[..., :1] - np.sum(left * right, axis=-1, keepdims=True)
    vector = a[..., :1] * right + b[..., :1] * left + np.cross(left, right)
    return np.concatenate((scalar, vector), axis=-1)


def inv(a):
    return a * np.array([1, -1, -1, -1])


def scalar_distance_sq(a, b):
    return np.maximum(0, 2 * (1 - np.sum(a * b, axis=-1)))


def axis_angles(size, rng):
    angle = rng.normal(size=(size, size, size, size, 4, 3))
    site = np.indices((size,) * 4)
    for mu in AXES:
        forest = site[mu] % 3 < 2
        for nu in range(mu + 1, 4):
            forest &= site[nu] % 3 == 0
        angle[..., mu, :][forest] = 0
    assert np.count_nonzero(np.linalg.norm(angle, axis=-1) == 0) == 80 * (size // 3) ** 4
    return angle


def exp_links(angles):
    half = np.linalg.norm(angles, axis=-1, keepdims=True) / 2
    return np.concatenate((np.cos(half), angles * np.sinc(half / np.pi) / 2), axis=-1)


def faces(links):
    for mu, nu in combinations(AXES, 2):
        a = links[..., mu, :]
        b = np.roll(links[..., nu, :], -1, axis=mu)
        c = np.roll(a, -1, axis=nu)
        d = links[..., nu, :]
        yield mul(mul(a, b), inv(mul(d, c)))


def wilson(links):
    return 4 * sum(float(np.sum(1 - face[..., 0])) for face in faces(links))


def staircase(coarse):
    fine_size = 3 * coarse.shape[0]
    sites = np.indices((fine_size,) * 4)
    out = np.zeros((fine_size,) * 4 + (4, 4))
    out[..., 0] = 1
    anchors = tuple(sites // 3)
    for mu in AXES:
        crossing = sites[mu] % 3 == 2
        out[..., mu, :][crossing] = coarse[anchors + (mu,)][crossing]
    return out


def log_one_link_normalizer(x):
    out = np.zeros_like(x)
    nonzero = x > 0
    z = x[nonzero]
    out[nonzero] = z + np.log(2 * ive(1, z) / z)
    return out


def normalized_kernels(fine, coarse, g):
    """Sum exact V_g on the 81-path forest fiber with kappa=1."""
    size = fine.shape[0]
    coarse_sites = 3 * np.indices((size // 3,) * 4)
    inverse_g_sq = 1 / g**2
    total = 0
    for mu in AXES:
        averaged = np.zeros_like(coarse[..., mu, :])
        for r in product(range(3), repeat=4):
            pos = (coarse_sites + np.array(r).reshape(4, 1, 1, 1, 1)) % size
            straight = np.zeros_like(averaged)
            straight[..., 0] = 1
            for _ in range(3):
                straight = mul(straight, fine[tuple(pos) + (mu,)])
                pos[mu] = (pos[mu] + 1) % size
            averaged += straight / 81
        h = np.linalg.norm(averaged, axis=-1)
        q = np.sum(averaged * coarse[..., mu, :], axis=-1)
        v = 4 * (1 - q) + (log_one_link_normalizer(4 * h * inverse_g_sq)
                           - log_one_link_normalizer(np.array(4 * inverse_g_sq))) / inverse_g_sq
        assert np.min(v) >= -3e-14
        assert np.max(v - 4 * (1 - q)) <= 3e-14
        total += np.sum(v)
    return float(total)


def check_geometry():
    rng = np.random.default_rng(399)
    fine_angles, coarse_angles = axis_angles(9, rng), axis_angles(3, rng)
    terminal = np.broadcast_to(UNIT, (1, 1, 1, 1, 4, 4))
    for g in (0.13, 0.7):
        for scale in (0.006, 0.15, 1.3):
            U, B = exp_links(scale * fine_angles), exp_links(scale * coarse_angles)
            E = staircase(B)
            sw_u, sw_b = wilson(U), wilson(B)
            assert abs(wilson(E) - 9 * sw_b) < 9e-10
            v1, v2 = normalized_kernels(U, B, g), normalized_kernels(B, terminal, g)
            relative = 4 * sum(float(np.sum(1 - mul(inv(ep), up)[..., 0]))
                               for ep, up in zip(faces(E), faces(U)))
            joint = sw_u + v1 + v2
            assert sw_b <= 2706 * sw_u + 96 * v1
            assert scalar_distance_sq(U, E).sum() <= 1704 * (relative + v1)
            assert scalar_distance_sq(B, UNIT).sum() <= 1704 * (sw_b + v2)
            squared = scalar_distance_sq(U, UNIT).sum() + scalar_distance_sq(B, UNIT).sum()
            assert squared <= 419610000 * joint
            print(f"N=9, g={g:g}, angle scale={scale:g}: S={joint:.8g}, angle-distance ratio={squared/joint:.8g}")
    assert 1704 * (2 * (2 + 18 * 2706) + 55 * 2706) == 419610000


def check_projection():
    # Exact translation-invariant toy law with both total-covariance terms nonzero.
    local_law = {(b, noise): Fraction(1, 4) for b, noise in product((-1, 1), repeat=2)}
    for n in (1, 2, 3, 4):
        data = []
        for configuration in product(local_law, repeat=n):
            bs = tuple(b for b, _ in configuration)
            fs = tuple(Fraction(2 * b + 3 * noise + b * noise)
                       for b, noise in configuration)
            hs = tuple(Fraction(b + 4 * noise + 2 * b * noise)
                       for b, noise in configuration)
            data.append((Fraction(1, 4**n), bs, fs[0], sum(fs) / n, sum(hs)))
        ef = sum(w * f for w, _, f, _, _ in data)
        eh = sum(w * h for w, _, _, _, h in data)
        assert ef == eh == 0
        total = sum(w * f * h for w, _, f, _, h in data)
        projected = []
        for bs in {row[1] for row in data}:
            fiber = [row for row in data if row[1] == bs]
            q = sum(row[0] for row in fiber)
            f = sum(row[0] * row[2] for row in fiber) / q
            avg = sum(row[0] * row[3] for row in fiber) / q
            h = sum(row[0] * row[4] for row in fiber) / q
            local_product = sum(row[0] * row[2] * row[4] for row in fiber) / q
            projected.append((q, f * h, avg * h, local_product - f * h))
        outer = sum(q * a for q, a, _, _ in projected)
        averaged_outer = sum(q * b for q, _, b, _ in projected)
        inner = sum(q * c for q, _, _, c in projected)
        assert total == 16 and outer == averaged_outer == 2 and inner == 14
        variance_f_average = sum(w * avg**2 for w, _, _, avg, _ in data)
        variance_h_total = sum(w * h**2 for w, _, _, _, h in data)
        assert variance_f_average == Fraction(14, n)
        assert variance_h_total == 21 * n
    print("Exact projection on 4 finite translation-invariant diagnostic laws passed.")


if __name__ == "__main__":
    check_geometry()
    check_projection()
