"""Finite exact Wilson axial contacts and pointwise Fourier tests.

OpenAI Codex GPT-6 /root under Li Botao. Uses fractions for the
momentum identities and reduction modulo 65537 for the matrix tests.
"""

from fractions import Fraction as F
from itertools import product

import numpy as np

checks = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def equal(a, b):
    global checks
    z = np.asarray(a) - np.asarray(b)
    if np.any(z % prime):
        raise AssertionError((checks, np.argwhere(z % prime)[:2]))
    checks += z.size


# Rational points on each half-angle circle, including corner options.
pairs = [
    (F(2 * t, 1 + t * t), F(1 - t * t, 1 + t * t))
    for t in (F(0), F(1, 3), F(-2, 5), F(1), F(-1))
]
for p in product(pairs, repeat=4):
    s, c = zip(*p)
    h = tuple(2 * x for x in s)
    u = sum(x * x for x in h)
    if not u:
        continue
    w = u / 2
    f = w * w + sum((x * y) ** 2 for x, y in zip(c, h))
    check(u <= f <= 64)
    proj = [[int(i == j) - h[i] * h[j] / u for j in range(4)] for i in range(4)]
    check(sum(proj[i][i] for i in range(4)) == 3)
    for col in proj:
        check(sum(x * y for x, y in zip(col, h)) == 0)
    factor = sum(proj[i][i] * c[i] ** 2 for i in range(4))
    check(factor == 4 - f / u)
    check(3 / u + factor / f == 2 / u + 4 / f)
    for n in (1, 2, 4, 9, 16):
        multiplier = 1 - f / 64
        check(sum(multiplier**j for j in range(n)) / 64 == (1 - multiplier**n) / f)

for radius in range(2, 43):
    tent = [max(0, radius - abs(i)) for i in range(-radius - 1, radius + 2)]
    check(sum(tent) == radius**2)
    check(sum(abs(2 * y - x - z) for x, y, z in zip(tent, tent[1:], tent[2:])) == 4)

# All matrix multiplication below uses int64. Two reduced residues
# multiply to at most 2**32 and inner dimensions are at most 192.
prime = 65537
imag = 256
half = pow(2, -1, prime)
step = pow(64, -1, prime)
i2 = np.eye(2, dtype=np.int64)
i3 = np.eye(3, dtype=np.int64)
i4 = np.eye(4, dtype=np.int64)
eps = np.array([[0, 1], [-1, 0]], dtype=np.int64)
swap = np.array([[0, 1], [1, 0]], dtype=np.int64)
z = np.diag([1, -1]).astype(np.int64)
charge = np.kron(swap, eps)
rng = np.random.default_rng(20261222)
check(imag**2 % prime == prime - 1)


def mm(*arrays):
    result = arrays[0] % prime
    for a in arrays[1:]:
        result = (result @ (a % prime)) % prime
    return result


def spin(i):
    return [np.kron(z, i2)] + [
        (i * np.kron(eps, a)) % prime for a in (swap, -i * eps, z)
    ]


gamma = spin(imag)
conj_gamma = spin(-imag)
axial = mm(charge, *gamma)
equal(axial.T, -axial)
for mu, nu in product(range(4), repeat=2):
    a, b = gamma[mu], gamma[nu]
    equal(mm(a, b) + mm(b, a), 2 * int(mu == nu) * i4)
    equal(mm(a.T, axial), mm(axial, a))
    equal(a.T, conj_gamma[mu])


def rotation():
    # Adjoint rotations from arbitrary integer quaternions.
    while True:
        x = rng.integers(-7, 8, size=4)
        norm = int(x @ x)
        if norm:
            break
    a, b, c = x[1:]
    cross = np.array([[0, -c, b], [c, 0, -a], [-b, a, 0]])
    m = (2 * x[0] ** 2 - norm) * i3 + 2 * np.outer(x[1:], x[1:]) + 2 * x[0] * cross
    m = (pow(norm, -1, prime) * m) % prime
    equal(mm(m.T, m), i3)
    return m


sites = list(product(range(2), repeat=4))
v = len(sites)
total = 12 * v
identity = np.eye(total, dtype=np.int64)
diagonal = np.kron(np.eye(v, dtype=np.int64), np.kron(axial, i3))
origin = np.kron(axial, i3)
flat = np.tile(np.eye(12, dtype=np.int64), (v, 1))
shifts = []
for temporal_sign in (1, -1):
    shifts.clear()
    for mu in range(4):
        s = np.zeros((v, v, 3, 3), dtype=np.int64)
        for index, site in enumerate(sites):
            other = list(site)
            other[mu] = 1 - other[mu]
            seam = temporal_sign if mu == 0 and site[mu] == 1 else 1
            s[index, sites.index(tuple(other))] = seam * rotation()
        shifts.append(s)

    def lift(s, g):
        return np.einsum("xyij,ab->xaiybj", s, g).reshape(total, total) % prime

    hops = [lift(s, i4) for s in shifts]
    wilson = (4 * identity - half * sum(t + t.T for t in hops)) % prime
    parameter = rng.integers(-8, 9, size=v)
    alpha = np.diag(np.repeat(parameter, 12))
    soft = half * (mm(alpha, wilson) + mm(wilson, alpha)) % prime
    cols = np.vstack([np.kron(i4, rotation()) for _ in sites])

    def dirac(spin_matrices):
        diff = [lift(s, g) for s, g in zip(shifts, spin_matrices)]
        back = [lift(s.transpose(1, 0, 3, 2), g) for s, g in zip(shifts, spin_matrices)]
        return (wilson + half * (sum(diff) - sum(back))) % prime

    d = dirac(gamma)
    dc = dirac(conj_gamma)
    heat = (identity - step * mm(dc.T, d)) % prime
    heatc = (identity - step * mm(d.T, dc)) % prime
    equal(mm(heat.T, diagonal), mm(diagonal, heatc.T))
    x = xc = cols
    for n in range(6):
        equal(mm(x.T, diagonal), mm(origin, xc.T))
        contracted = mm(xc.T, soft, x)
        equal(mm(x.T, diagonal, soft, x), mm(origin, contracted))
        equal(mm(origin, contracted).T, -mm(origin, contracted))
        # Pointwise formula (10), summed with a nonconstant signed test.
        grad = np.zeros((12, 12), dtype=np.int64)
        lap = np.zeros(v, dtype=np.int64)
        for mu, hop in enumerate(hops):
            for shift in (hop, hop.T):
                f = (mm(shift, x) - x) % prime
                fc = (mm(shift, xc) - xc) % prime
                grad += mm(fc.T, alpha, f)
            for site_idx, site in enumerate(sites):
                other = list(site)
                other[mu] = 1 - other[mu]
                lap[site_idx] += (
                    parameter[site_idx] - parameter[sites.index(tuple(other))]
                )
        flux = mm(xc.T, np.diag(np.repeat(lap, 12)), x)
        equal(4 * contracted, grad + 2 * flux)
        if n == 1:
            check(bool(np.any(flux)))
        x, xc = mm(heat, x), mm(heatc, xc)

# Compare direct coefficient multiplication to the collapsed recursion
# (11) for noncommuting rectangular maps with a flat null column.
for dimension in (4, 9, 16):
    zero = np.zeros((dimension, 3), dtype=np.int64)
    base = np.eye(dimension, 3, dtype=np.int64)
    d0, d1, d2 = rng.integers(-8, 9, size=(3, dimension, dimension))
    d0[:, :3] = 0
    q1, q2 = rng.integers(-5, 6, size=(2, dimension, 3))
    jets = [base, q1, q2]
    first, second = q1, q2
    terms = [d0, d1, d2]
    heat = (np.eye(dimension, dtype=np.int64) - step * mm(d0.T, d0)) % prime
    for _ in range(24):
        # Full coefficient convolution.
        out = []
        for j in range(3):
            change = zero.copy()
            for i in range(j + 1):
                for k in range(j + 1 - i):
                    change += mm(terms[i].T, terms[k], jets[j - i - k])
            out.append((jets[j] - step * change) % prime)
        jets = out
        residual = (mm(d0, first) + mm(d1, base)) % prime
        second = (
            mm(heat, second)
            - step * (mm(d0.T, mm(d1, first) + mm(d2, base)) + mm(d1.T, residual))
        ) % prime
        first = (mm(heat, first) - step * mm(d0.T, d1, base)) % prime
        equal(jets[0], base)
        equal(jets[1], first)
        equal(jets[2], second)

print(f"PASS {checks} rational or modular scalar checks")
