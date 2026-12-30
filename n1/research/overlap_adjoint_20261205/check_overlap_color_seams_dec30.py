"""Finite checks for overlap_color_seams_dec30.md. They are models, not proofs."""
import itertools
import math

import numpy as np

rng = np.random.default_rng(20261230)
S = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
ONE = np.eye(2, dtype=complex)
OM = {0: 1j * S[0], 1: 1j * S[1]}                      # seams on two axes


def need(ok, text):
    if not ok:
        raise SystemExit("FAIL " + text)


def ad(u):
    return np.real(np.array([[np.trace(S[a] @ u @ S[b] @ u.conj().T) / 2 for b in range(3)] for a in range(3)]))


def haar():
    q = rng.normal(size=4)
    q /= np.linalg.norm(q)
    return q[0] * ONE + 1j * sum(q[i + 1] * S[i] for i in range(3))


def lie(u):                                             # antihermitian traceless part
    m = (u - u.conj().T) / 2
    return m - np.trace(m) / 2 * ONE


# 1. seams: anticommuting, commuting signs in the adjoint, invariant tensors
need(np.allclose(OM[0] @ OM[1], -OM[1] @ OM[0]), "anticommute")
A1, A2 = ad(OM[0]), ad(OM[1])
need(np.allclose(A1, np.diag([1, -1, -1])) and np.allclose(A2, np.diag([-1, 1, -1])), "adjoint signs")
for a in (A1, A2, A1 @ A2):
    need(math.isclose(np.prod(np.diag(a)), 1.0), "three-color tensor invariant")

# 2. a field with the seams on a 5 x 5 torus, as a field on the cover
n = 5
base = {(x, y, m): haar() for x in range(n) for y in range(n) for m in range(2)}


def om(v):
    return np.linalg.matrix_power(OM[0], v[0] % 4) @ np.linalg.matrix_power(OM[1], v[1] % 4)


def link(x, y, m, seams=True):
    u = base[(x % n, y % n, m)]
    if not seams:
        return u
    w = om((x // n, y // n))
    return w @ u @ w.conj().T


for x, y, m in itertools.product(range(-6, 7), range(-6, 7), range(2)):
    for ax in range(2):
        s = (n if ax == 0 else 0, n if ax == 1 else 0)
        need(np.allclose(link(x + s[0], y + s[1], m), OM[ax] @ link(x, y, m) @ OM[ax].conj().T), "cover field")


def plaq(x, y):
    return link(x, y, 0) @ link(x + 1, y, 1) @ link(x, y + 1, 0).conj().T @ link(x, y, 1).conj().T


def loop(x, y):                                         # one period along axis 0
    t = ONE
    for k in range(n):
        t = t @ link(x + k, y, 0)
    return t


# plaquette labels are single valued, the label of a period loop changes sign, its square does not
p0, p1 = lie(plaq(2, 1)), lie(plaq(2, 1 + n))
need(np.allclose(p1, OM[1] @ p0 @ OM[1].conj().T), "plaquette label")
h0, h1 = lie(loop(2, 1) @ OM[0]), lie(loop(2, 1 + n) @ OM[0])
need(np.linalg.norm(h0) > 1e-3 and np.allclose(h1, -OM[1] @ h0 @ OM[1].conj().T), "period loop changes sign")
r0, r1 = ad(loop(2, 1) @ OM[0]), ad(loop(2, 1 + n) @ OM[0])
need(np.allclose(r1, A2 @ r0 @ A2.T), "adjoint period loop")

# 3. frames: no SU(2) frame field, but a frame field in SU(2)/{+1,-1}
g = haar()
u12, u21 = g @ OM[0].conj().T @ OM[1].conj().T, g @ OM[1].conj().T @ OM[0].conj().T
need(np.allclose(u12, -u21) and np.allclose(ad(u12), ad(u21)), "frames up to sign")

# 4. a cell rule with a net, before and after the normalization by a tree
cell = [(0, 1), (1, 2), (2, 3), (3, 0)]
tree = [(0, 1), (1, 2), (2, 3)]
net = [[haar() for _ in range(4)] for _ in range(40)]


def raw(v):                                             # nearest pure gauge field in the net
    cost = [max(np.linalg.norm(v[e] - f[e[0]].conj().T @ f[e[1]], 2) for e in cell) for f in net]
    f = net[int(np.argmin(cost))]
    return {e: f[e[0]].conj().T @ f[e[1]] for e in cell}


def flip(v, z):
    return {e: z[e[0]] * z[e[1]] * v[e] for e in cell}


def normal(v):
    z = [1, 0, 0, 0]
    for a, b in tree:
        z[b] = z[a] * (1 if np.trace(v[(a, b)]).real >= 0 else -1)
    return flip(raw(flip(v, z)), z)


bad = 0
for _ in range(60):
    v = {e: haar() for e in cell}
    z = [int(q) for q in rng.choice([-1, 1], size=4)]
    a, b = raw(flip(v, z)), flip(raw(v), z)
    bad += not all(np.allclose(a[e], b[e]) for e in cell)
    a, b = normal(flip(v, z)), flip(normal(v), z)
    need(all(np.allclose(a[e], b[e]) for e in cell), "normalized rule covariant under signs")
need(bad > 20, "raw rule should not be covariant")


# 5. closed adjoint walks on a set: equal on a lift, different on a winding set
def hop(cover, field, wrap):
    idx = {s: i for i, s in enumerate(cover)}
    m = np.zeros((3 * len(cover),) * 2)
    for (x, y), i in idx.items():
        for ax, d in enumerate(((1, 0), (0, 1))):
            t = (x + d[0], y + d[1])
            tw = np.eye(3)
            if wrap and t not in idx:
                for v in itertools.product((-1, 0, 1), repeat=2):
                    if (t[0] - n * v[0], t[1] - n * v[1]) in idx:
                        tw = wrap(v)
                        t = (t[0] - n * v[0], t[1] - n * v[1])
                        break
            if t in idx:
                j = idx[t]
                k = ad(field(x, y, ax)) @ tw
                m[3 * i:3 * i + 3, 3 * j:3 * j + 3] += k
                m[3 * j:3 * j + 3, 3 * i:3 * i + 3] += k.T
    return m


box = [(x, y) for x in range(3, 7) for y in range(3, 7)]    # crosses both seams, no winding
values = {(x, y, m): link(x, y, m) for x, y in box for m in range(2)}
ha = hop(box, lambda x, y, m: values[(x, y, m)], None)      # read as an A field on the lift
hp = hop(box, link, None)
for k in range(2, 9):
    need(np.isclose(np.trace(np.linalg.matrix_power(ha, k)), np.trace(np.linalg.matrix_power(hp, k))), "nonwinding walks")
full = [(x, y) for x in range(n) for y in range(n)]
cases = [(lambda x, y, m: link(x, y, m, False), lambda v: np.eye(3) * (-1) ** (v[0] + v[1])),
         (link, lambda v: ad(om(v)))]
for field, wrap in cases:                               # torus trace = sum over sites of the walks on a lift
    f = hop(full, field, wrap)
    for k in (2, 3, 4, 5):
        lift = 0.0
        for x, y in full:
            ball = [(x + a, y + b) for a in range(-3, 4) for b in range(-3, 4)]
            m = np.linalg.matrix_power(hop(ball, field, None), k)
            i = 3 * ball.index((x, y))
            lift += np.trace(m[i:i + 3, i:i + 3])
        gap = abs(np.trace(np.linalg.matrix_power(f, k)) - lift)
        need(gap < 1e-9 if k < n else gap > 1e-3, "only winding walks see the torus")

# 6. a gapped kernel on the torus is the sum of its images with the signs of each color
mass, big = 1.0, 40
for signs in ((1, -1), (-1, 1), (-1, -1)):
    for side in (6, 8, 10):
        def green(size, bc):
            t = np.roll(np.eye(size), 1, axis=1)
            t[-1, 0] = bc
            lap = 2 * np.eye(size) - t - t.T
            return lap
        k = np.kron(green(side, signs[0]), np.eye(side)) + np.kron(np.eye(side), green(side, signs[1]))
        c = np.linalg.inv(k + mass * np.eye(side * side))[0].reshape(side, side)
        kk = 2 * np.pi * np.arange(8 * side) / (8 * side)
        kx, ky = np.meshgrid(kk, kk, indexing="ij")
        sym = 1 / (mass + 4 - 2 * np.cos(kx) - 2 * np.cos(ky))
        cov = np.real(np.fft.ifft2(sym))
        s = np.zeros((side, side))
        for v in itertools.product(range(-3, 4), repeat=2):
            for x, y in itertools.product(range(side), repeat=2):
                s[x, y] += signs[0] ** abs(v[0]) * signs[1] ** abs(v[1]) * cov[(x + v[0] * side) % (8 * side), (y + v[1] * side) % (8 * side)]
        need(np.max(np.abs(s - c)) < 1e-6, "images with signs")
        need(abs(c[0, 0] - cov[0, 0]) < 4 * math.exp(-0.9 * side), "error of the nearest image")

# 7. the sum over levels: growth C L^4 against winding
for L in (27, 81, 243):
    for C in (2.0, 50.0):
        c = 0.05
        nu0 = 6 * math.log(2 * C * L ** 4) / c
        for nu in (nu0, 2 * nu0, 10 * nu0):
            total = sum(math.exp(j * math.log(C * L ** 4) - 2 * c * (L / 2) ** j * nu) for j in range(0, 12) if (L / 2) ** j * nu < 1e200)
            need(total <= math.exp(-c * nu), "sum over levels")
print("PASS")
