"""Finite checks for README.md in this directory (needs NumPy).

Part A: random charge-symmetric Ginsparg-Wilson matrices with prescribed heights.
Part B: free adjoint Majorana bilinears at small pair size.
Part C: the free spinor kernel on an antiperiodic torus of side one at short distance.
Nothing here samples the interacting theory.
"""
import itertools
import math
import numpy as np

rng = np.random.default_rng(20261229)
count = 0


def ok(condition, label):
    global count
    count += 1
    if not condition:
        raise SystemExit("FAILED: " + label)


def pf(a):
    """Pfaffian by expansion along the first row."""
    n = len(a)
    if n == 0:
        return 1.0
    if n % 2:
        return 0.0
    total = 0.0
    for j in range(1, n):
        keep = [k for k in range(1, n) if k != j]
        total = total + (-1) ** (j - 1) * a[0, j] * pf(a[np.ix_(keep, keep)])
    return total


def model(heights, m):
    """D = c^2 + c sqrt(1-c^2) J on 4-dimensional blocks, in a random unitary basis."""
    p = len(heights)
    s1, s3 = np.array([[0, 1], [1, 0]]), np.diag([1, -1])
    eps, one = np.array([[0, 1], [-1, 0]]), np.eye(2)
    jj, gg, cc = np.kron(1j * s1, one), np.kron(s3, one), np.kron(one, eps)
    big = lambda blocks: sum(np.kron(np.diag(np.eye(p)[i]), b) for i, b in enumerate(blocks))
    d = big([c * c * np.eye(4) + c * math.sqrt(1 - c * c) * jj for c in heights])
    g, ch = big([gg] * p), big([cc] * p)
    q, r = np.linalg.qr(rng.normal(size=(4 * p, 4 * p)) + 1j * rng.normal(size=(4 * p, 4 * p)))
    u = q * (np.diag(r) / abs(np.diag(r)))
    ui = u.conj().T
    d, g, ch = u @ d @ ui, u @ g @ ui, ui.T @ ch @ ui
    e = [u @ big([np.eye(4) * (i == k) for i in range(p)]) @ ui for k in range(p)]
    dm = m * np.eye(4 * p) + (1 - m) * d
    return d, g, ch, e, (np.eye(4 * p) - d) @ np.linalg.inv(dm)


def part_a():
    a = 0.01
    for trial in range(60):
        n_low = 1 + trial % 3
        low = sorted(rng.uniform(0.02, 0.2, n_low) * a)
        high = sorted(rng.uniform(2, 60, 4 - n_low) * a)
        d, g, ch, e, k = model(low + high, 0.001 * a)
        size = len(d)
        ident = np.eye(size)
        ci = np.linalg.inv(ch)
        ok(np.allclose(d + d.conj().T, 2 * d.conj().T @ d), "Ginsparg-Wilson")
        ok(np.allclose(d.T, ch @ d @ ci) and np.allclose(ch.T, -ch), "charge")
        ok(np.allclose(g @ d @ g, d.conj().T), "chirality")
        e_low = sum(e[:n_low])
        ok(np.allclose(e_low @ k, k @ e_low), "projection commutes with K")
        ok(np.allclose(e_low @ k @ ci, k @ ci @ e_low.T), "both ends are cut")
        rank = 4 * n_low
        for n in (2, 4, 6, 8):
            x = (rng.normal(size=(n, size)) + 1j * rng.normal(size=(n, size))) * math.sqrt(a)
            form = x @ e_low @ k @ ci @ x.T
            ok(np.allclose(form, -form.T), "skew form")
            scale = np.linalg.norm(form, 2) ** (n // 2)
            value = abs(pf(form)) / scale
            ok(value < 1e-10 if rank < n else value > 1e-10, "Pfaffian and rank")
        # The observer has fewer outputs than there are low modes.
        for outputs in range(1, rank + 3):
            b = (rng.normal(size=(outputs, size)) + 1j * rng.normal(size=(outputs, size)))
            proj = b.conj().T @ np.linalg.solve(b @ b.conj().T, b)
            basis = np.linalg.svd(e_low)[0][:, :rank]
            gamma = np.linalg.eigvalsh(basis.conj().T @ proj @ basis)[0]
            if outputs < rank:
                ok(abs(gamma) < 1e-12, "gamma is zero")
                null = np.linalg.svd(b @ basis)[2].conj().T[:, outputs:]
                v = basis @ null[:, 0]
                ok(np.linalg.norm(b @ v) < 1e-10 * np.linalg.norm(b), "v is unobserved")
                energy = np.linalg.norm(d @ v) / np.linalg.norm(v)
                ok(energy <= max(low) * (1 + 1e-9), "v has low height")
            else:
                ok(gamma > 1e-12, "generic observer sees all low modes")
                w = (ident - proj) @ (rng.normal(size=size) + 1j * rng.normal(size=size))
                bound = min(high) ** 2 * gamma * np.linalg.norm(w) ** 2
                ok(np.linalg.norm(d @ w) ** 2 >= bound * (1 - 1e-9), "coercive bound")


def gammas():
    s = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    z = np.zeros((2, 2))
    out = [np.block([[z, -1j * t], [1j * t, z]]) for t in s]
    out.append(np.block([[z, np.eye(2)], [np.eye(2), z]]))
    return out


def part_b():
    g = gammas()
    g5 = g[0] @ g[1] @ g[2] @ g[3]
    ok(np.allclose(g5, np.diag(np.diag(g5))), "chiral basis")
    charge = next(c for c in (g[1] @ g[3], g[0] @ g[2])
                  if all(np.allclose(c @ m @ np.linalg.inv(c), -m.T) or
                         np.allclose(c @ m @ np.linalg.inv(c), m.T) for m in g))
    ci = np.linalg.inv(charge)

    def two_point(x):
        return sum(x[i] * g[i] for i in range(4)) @ ci / (math.pi ** 2 * (x @ x) ** 2)

    x0 = rng.normal(size=4)
    ok(np.allclose(two_point(x0), -two_point(-x0).T), "Majorana antisymmetry")
    ok(np.allclose(two_point(x0)[:2, :2], 0) and np.allclose(two_point(x0)[2:, 2:], 0),
       "equal chiralities do not contract")

    def bilinears(points, sides):
        """Mean of prod_i sum_a X_1^a X_2^a at points[i], in the chirality sides[i]."""
        total = 0
        for colors in itertools.product(range(3), repeat=len(points)):
            slots = [(i, 2 * sides[i] + s, colors[i]) for i in range(len(points)) for s in (0, 1)]
            mat = np.zeros((len(slots),) * 2, complex)
            for p, (i, al, ca) in enumerate(slots):
                for q, (j, be, cb) in enumerate(slots):
                    if i != j and ca == cb:
                        mat[p, q] = two_point(points[i] - points[j])[al, be]
            total += pf(mat)
        return total

    unit = np.array([0, 0, 0, 1.0])
    for r in (0.3, 1.0, 2.5):
        pair = bilinears([np.zeros(4), r * unit], [0, 1])
        ok(math.isclose(abs(pair), 3 / (math.pi ** 4 * r ** 6), rel_tol=1e-12), "pair value")
        ok(abs(bilinears([np.zeros(4), r * unit], [0, 0])) < 1e-14, "charge selection")
    rows = []
    centers = [np.zeros(4), np.array([1.0, 0.2, -0.1, 0.3])]
    direction = np.array([0.6, 0.0, 0.0, 0.8])
    for eps in (0.4, 0.2, 0.1, 0.05):
        pts = [c + s * eps * direction for c in centers for s in (0, 1)]
        pair = bilinears(pts[:2], [0, 1])
        rows.append(abs(bilinears(pts, [0, 1, 0, 1]) / pair ** 2 - 1))
    ok(rows[-1] < 1e-6, "clusters factor")
    ratios = [rows[i] / rows[i + 1] for i in range(3)]
    ok(ratios == sorted(ratios) and 60 < ratios[-1] < 64.5, "sixth power of the pair size")
    return rows


def part_c():
    """Heat kernel form of the gradient of the Green function, minus its infinite-volume part."""
    n = np.arange(-60, 61)
    time = np.exp(np.arange(-13, 3.5, 0.01))
    direction = np.array([0.5, 0.1, -0.3, 0.8])
    direction /= np.linalg.norm(direction)
    out = []
    for r in (0.2, 0.1, 0.05, 0.025):
        whole, single = np.ones((4, len(time))), np.ones((4, len(time)))
        for mu in range(4):
            for i in range(4):
                y = r * direction[i] + n[:, None]
                g = np.exp(-y * y / (4 * time)) / np.sqrt(4 * math.pi * time)
                if i == mu:
                    g = -y / (2 * time) * g
                whole[mu] *= ((-1.0) ** n) @ g
                single[mu] *= g[60]
        torus = (whole * time).sum(1) * 0.01
        plane = -2 * direction / (4 * math.pi ** 2 * r ** 3)
        ok(np.allclose((single * time).sum(1) * 0.01, plane, rtol=1e-3), "infinite kernel")
        difference = ((whole - single) * time).sum(1) * 0.01
        ok(np.allclose(torus, plane, atol=0.05 * np.linalg.norm(plane)), "same short distance")
        out.append(np.linalg.norm(difference) / np.linalg.norm(plane))
    ratios = [out[i] / out[i + 1] for i in range(3)]
    # The difference is harmonic near zero. Cubic symmetry removes its quadratic part,
    # so its gradient is of order r^3, against r^-3 for the kernel.
    ok(abs(ratios[-1] - 64) < 0.5, "sixth power of distance over side")
    return out


part_a()
errors = part_b()
torus_errors = part_c()
print("relative cluster errors at pair size 0.4, 0.2, 0.1, 0.05:",
      " ".join(f"{e:.1e}" for e in errors))
print("relative torus errors at distance/side 0.2, 0.1, 0.05, 0.025:",
      " ".join(f"{e:.1e}" for e in torus_errors))
print(f"{count} checks passed")
