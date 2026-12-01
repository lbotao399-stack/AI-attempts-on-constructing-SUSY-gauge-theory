"""Finite replay for the B08 Wilson-Majorana soft-mass condition (README.md in this directory).

Checks executed:
1. two-probe linear algebra of README sections 2-3 (exact, SymPy);
2. the Fourier form of the current identity, current_and_ward.md (10)-(12), at linear order
   in the link field (exact rational identity in e^{ik}, e^{ip});
3. the bare-mass response (3.1) for every even Grassmann monomial of degree <= 4 on a
   six-generator Majorana Gaussian (exact polynomial identity in m, kernel points included);
4. Gaussian (order g^2, trivial vacuum) evaluation of the condition on thermal N^4 lattices:
   the timeslice Ward identity (2.1), nondegeneracy, the soft-mass functional and its probe spread.

These are checks of the executed finite statements. They prove no interacting estimate.
"""

from itertools import combinations
from pathlib import Path
import json

import numpy as np
import sympy as sp

PLANES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


# ------------------------------------------------------------------ Clifford data (project basis)

def clifford():
    pauli = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
    zero = np.zeros((2, 2), complex)
    gamma = [np.diag([1, 1, -1, -1]).astype(complex)]
    gamma += [np.block([[zero, 1j * s], [-1j * s, zero]]) for s in pauli]
    eps = np.array([[0, 1], [-1, 0]], complex)
    charge = np.block([[zero, eps], [eps, zero]])
    for a in range(4):
        assert np.allclose(gamma[a].T @ charge, -charge @ gamma[a])
        for b in range(4):
            assert np.allclose(gamma[a] @ gamma[b] + gamma[b] @ gamma[a], 2 * (a == b) * np.eye(4))
    assert np.allclose(charge.T, -charge)
    return gamma, charge


GAMMA, CHARGE = clifford()


# ------------------------------------------------------------------ 1. two-probe algebra

def check_two_probe_algebra():
    m, zeta = sp.symbols("m zeta")
    b1, b2, t1, t2, c1, c2 = sp.symbols("b1 b2 tau1 tau2 c1 c2")
    s1, s2 = -b1 - m * c1, -b2 - m * c2                       # (2.1)
    delta = c1 * t2 - c2 * t1
    soft = (s2 * t1 - s1 * t2) / delta
    mix = (s1 * c2 - s2 * c1) / delta
    mu = (b1 * t2 - b2 * t1) / delta
    assert sp.simplify(soft - m - mu) == 0
    assert sp.simplify(s1 + mix * t1 + soft * c1) == 0 and sp.simplify(s2 + mix * t2 + soft * c2) == 0
    assert sp.simplify(b1 - mix * t1 - mu * c1) == 0 and sp.simplify(b2 - mix * t2 - mu * c2) == 0
    # probe-plane covariance
    l11, l12, l21, l22 = sp.symbols("l11 l12 l21 l22")
    rot = lambda x1, x2: (l11 * x1 + l12 * x2, l21 * x1 + l22 * x2)
    S1, S2 = rot(s1, s2); T1, T2 = rot(t1, t2); C1, C2 = rot(c1, c2)
    D = C1 * T2 - C2 * T1
    assert sp.simplify(D - (l11 * l22 - l12 * l21) * delta) == 0
    assert sp.simplify((S2 * T1 - S1 * T2) / D - soft) == 0
    assert sp.simplify((S1 * C2 - S2 * C1) / D - mix) == 0
    # S_0 -> S_0 + zeta T_0
    u1, u2 = s1 + zeta * t1, s2 + zeta * t2
    assert sp.simplify((u2 * t1 - u1 * t2) / delta - soft) == 0
    assert sp.simplify((u1 * c2 - u2 * c1) / delta - mix + zeta) == 0     # A -> A - zeta
    # response (3.4): d/dm of each hatted amplitude is minus its Sigma-inserted partner
    f = {name: sp.Function(name)(m) for name in ("b1", "b2", "t1", "t2", "c1", "c2")}
    ins = {name: sp.Symbol(name + "S") for name in f}
    num = f["b1"] * f["t2"] - f["b2"] * f["t1"]
    den = f["c1"] * f["t2"] - f["c2"] * f["t1"]
    derivative = sp.diff(num / den, m).subs({sp.Derivative(f[k], m): -ins[k] for k in f})
    formula = (-(ins["b1"] * f["t2"] + f["b1"] * ins["t2"] - ins["b2"] * f["t1"] - f["b2"] * ins["t1"])
               + (num / den) * (ins["c1"] * f["t2"] + f["c1"] * ins["t2"] - ins["c2"] * f["t1"] - f["c2"] * ins["t1"])) / den
    assert sp.simplify(derivative - formula) == 0
    return 9


# ------------------------------------------------------------------ 2. Fourier current identity

def check_fourier_current_identity():
    g = [sp.Matrix(x) for x in GAMMA]
    z = sp.symbols("z0:4"); w = sp.symbols("w0:4")
    fs = dict(zip(PLANES, sp.symbols("f01 f02 f03 f12 f13 f23")))
    F = lambda a, b: 0 if a == b else (fs[a, b] if a < b else -fs[b, a])
    sin = lambda x: (x - 1 / x) / (2 * sp.I)
    gF = sum((g[r] * g[s] * fs[r, s] for r, s in PLANES), sp.zeros(4))
    left = sum((sp.I * (sin(z[mu] * w[mu]) - sin(w[mu])) * gF * g[mu] for mu in range(4)), sp.zeros(4))
    r_product = sum((sp.Rational(1, 2) * ((z[mu] - 1) * (w[mu] - 1) - (1 / z[mu] - 1) * (1 / w[mu] - 1)) * gF * g[mu]
                     for mu in range(4)), sp.zeros(4))
    r_bianchi = sum((g[r] * g[s] * g[mu] * sp.I * sin(z[mu]) * fs[r, s]
                     for r, s in PLANES for mu in range(4) if mu not in (r, s)), sp.zeros(4))
    vector = sum((g[nu] * sp.I * sin(z[mu]) * F(mu, nu) for mu in range(4) for nu in range(4)), sp.zeros(4))
    residual = (left - r_product - r_bianchi + vector).applyfunc(sp.simplify)
    assert residual == sp.zeros(4)
    return 16


# ------------------------------------------------------------------ 3. bare-mass response

def grassmann_mul(x, y):
    out = {}
    for a, p in x.items():
        for b, q in y.items():
            if a & b:
                continue
            sign, bits = 1, b
            while bits:
                low = bits & -bits
                if bin(a >> low.bit_length()).count("1") % 2:
                    sign = -sign
                bits ^= low
            key = a | b
            out[key] = sp.expand(out.get(key, 0) + sign * p * q)
    return {k: v for k, v in out.items() if v != 0}


def check_mass_response(n=6, seed=20261124):
    rng = np.random.default_rng(seed)
    m = sp.Symbol("m")
    a0 = sp.zeros(n)
    for i, j in combinations(range(n), 2):
        a0[i, j] = int(rng.integers(-3, 4)); a0[j, i] = -a0[i, j]
    c0 = sp.zeros(n)
    for i in range(0, n, 2):
        c0[i, i + 1], c0[i + 1, i] = 1, -1
    gen = lambda i: {1 << i: sp.Integer(1)}
    quad = {}
    sigma = {}
    for i, j in combinations(range(n), 2):
        pair = grassmann_mul(gen(i), gen(j))
        for key, value in pair.items():
            quad[key] = quad.get(key, 0) - (a0[i, j] + m * c0[i, j]) * value
            if c0[i, j] != 0:
                sigma[key] = sigma.get(key, 0) + c0[i, j] * value
    weight, term = {0: sp.Integer(1)}, {0: sp.Integer(1)}
    for k in range(1, n // 2 + 1):
        term = {key: sp.expand(v / k) for key, v in grassmann_mul(term, quad).items()}
        for key, v in term.items():
            weight[key] = sp.expand(weight.get(key, 0) + v)
    top = (1 << n) - 1
    berezin = lambda x: x.get(top, sp.Integer(0))
    partition = sp.Poly(berezin(weight), m)
    assert partition.degree() == n // 2
    count = 0
    for degree in (0, 2, 4):
        for sites in combinations(range(n), degree):
            phi = {0: sp.Integer(1)}
            for i in sites:
                phi = grassmann_mul(phi, gen(i))
            value = berezin(grassmann_mul(weight, phi))
            inserted = berezin(grassmann_mul(weight, grassmann_mul(phi, sigma)))
            assert sp.expand(sp.diff(value, m) + inserted) == 0
            count += 1
    real_roots = [r for r in sp.Poly(partition, m).nroots() if abs(sp.im(r)) < 1e-12]
    assert real_roots, "the test family must contain a kernel point"
    return count, len(real_roots)


# ------------------------------------------------------------------ 4. Gaussian thermal lattice

def tree_level(N, m, t, probe):
    """Order-g^2 amplitudes on the N^4 lattice, antiperiodic gluino time, with g^2 stripped."""
    g, cinv = GAMMA, np.linalg.inv(CHARGE)
    volume_s = N**3
    grid = 2 * np.pi * np.arange(N) / N
    k1, k2, k3 = np.meshgrid(grid, grid, grid, indexing="ij")
    kvec = [None, k1.ravel(), k2.ravel(), k3.ravel()]
    k0 = 2 * np.pi * np.arange(N) / N
    kk = [np.broadcast_to(k0[:, None], (N, volume_s))] + [np.broadcast_to(kvec[j][None, :], (N, volume_s)) for j in (1, 2, 3)]
    khat = [2 * np.sin(x / 2) for x in kk]
    half = [np.cos(x / 2) for x in kk]
    k2sum = sum(x * x for x in khat)
    inverse = np.where(k2sum > 1e-14, 1 / np.where(k2sum > 1e-14, k2sum, 1), 0.0)   # zero mode removed
    curv = np.zeros((N, volume_s, 6, 6))
    for A, (r, s) in enumerate(PLANES):
        for B, (a, b) in enumerate(PLANES):
            proj = (khat[r] * khat[a] * (s == b) - khat[r] * khat[b] * (s == a)
                    - khat[s] * khat[a] * (r == b) + khat[s] * khat[b] * (r == a))
            curv[:, :, A, B] = half[r] * half[s] * half[a] * half[b] * proj * inverse
    X = np.fft.ifft(curv, axis=0)                                # clover two-point, (time, spatial momentum)
    p0 = (2 * np.arange(N) + 1) * np.pi / N                      # antiperiodic gluino frequencies
    pp = [np.broadcast_to(p0[:, None], (N, volume_s))] + [np.broadcast_to(-kvec[j][None, :], (N, volume_s)) for j in (1, 2, 3)]
    mass = m + sum(1 - np.cos(x) for x in pp)
    den = mass * mass + sum(np.sin(x) ** 2 for x in pp)
    dinv = (mass / den)[..., None, None] * np.eye(4) - 1j * sum((np.sin(pp[mu]) / den)[..., None, None] * g[mu] for mu in range(4))
    Y = np.fft.ifft(dinv, axis=0) * np.exp(1j * np.pi * np.arange(N) / N)[:, None, None, None]
    sink = [None] + [np.sin(kvec[j]) for j in (1, 2, 3)]
    cosk = sum(np.cos(kvec[j]) for j in (1, 2, 3))
    blank = np.zeros((4, 4), complex)
    p_chi = np.array([g[r] @ g[s] for r, s in PLANES])
    p_s0 = np.array([g[r] @ g[s] @ g[0] for r, s in PLANES])
    p_t0 = np.array([g[s] if r == 0 else blank for r, s in PLANES])
    probes = {"chi": p_chi,
              "chiE": np.array([g[r] @ g[s] if r == 0 else blank for r, s in PLANES]),
              "chiB": np.array([g[r] @ g[s] if r != 0 else blank for r, s in PLANES])}
    qt = np.einsum("lm,bnm->bln", cinv, probes[probe])

    def corr(fx, ly, p):
        m1 = np.einsum("kab,aij->kbij", fx, p)
        m2 = np.einsum("kbij,kjl->kbil", m1, ly)
        return 3 / volume_s * np.einsum("kbil,bln->in", m2, qt)

    def d_curv(mu):
        return 0.5 * (X[t + 1] - X[t - 1]) if mu == 0 else (1j * sink[mu])[:, None, None] * X[t]

    chi = corr(X[t], Y[t], p_chi)
    d_s0 = 0.5 * (corr(X[t + 1], Y[t + 1], p_s0) - corr(X[t - 1], Y[t - 1], p_s0))
    d_t0 = 0.5 * (corr(X[t + 1], Y[t + 1], p_t0) - corr(X[t - 1], Y[t - 1], p_t0))
    wilson = Y[t] - 0.5 * (Y[t + 1] + Y[t - 1]) + (3 - cosk)[:, None, None] * Y[t]
    r_product = 0.5 * (corr(X[t + 1] - X[t], Y[t + 1] - Y[t], p_s0) - corr(X[t - 1] - X[t], Y[t - 1] - Y[t], p_s0))
    r_bianchi = sum(corr(d_curv(mu), Y[t], np.array([g[r] @ g[s] @ g[mu] if mu not in (r, s) else blank for r, s in PLANES]))
                    for mu in range(4))
    vector = 0
    for mu in range(4):
        p = np.zeros((6, 4, 4), complex)
        for A, (r, s) in enumerate(PLANES):
            if mu == r:
                p[A] += g[s]
            if mu == s:
                p[A] -= g[r]
        vector = vector + corr(d_curv(mu), Y[t], p)
    defect = corr(X[t], wilson, p_chi) - r_product - r_bianchi + vector      # B_0 at order g^2, separated
    ward = float(np.max(np.abs(d_s0 + defect + m * chi)) / np.max(np.abs(chi)))
    functional = lambda matrix: np.array([np.trace(CHARGE @ matrix), np.trace(CHARGE @ g[0] @ matrix)])
    s, tau, c, b = functional(d_s0), functional(d_t0), functional(chi), functional(defect)
    assert max(np.max(np.abs(x.imag)) for x in (s, tau, c, b)) < 1e-12
    s, tau, c, b = s.real, tau.real, c.real, b.real
    delta = c[0] * tau[1] - c[1] * tau[0]
    return {"N": N, "mN": m * N, "t": t, "probe": probe, "ward_residual": ward,
            "N_soft": float(N * (s[1] * tau[0] - s[0] * tau[1]) / delta),
            "N_mu": float(N * (b[0] * tau[1] - b[1] * tau[0]) / delta),
            "A": float((s[0] * c[1] - s[1] * c[0]) / delta),
            "delta_over_c2tau1": float(delta / (c[1] * tau[0])),
            "N4_c2": float(N**4 * c[1]), "c1_over_c2": float(c[0] / c[1])}


def check_tree_level(sizes=(12, 18, 24), masses=(-1.0, 0.0, 1.0)):
    rows = []
    for N in sizes:
        for x in masses:
            for probe in ("chi", "chiE", "chiB"):
                rows.append(tree_level(N, x / N, N // 3, probe))
    for row in rows:
        assert row["ward_residual"] < 1e-10
        assert abs(row["delta_over_c2tau1"] + 1) < 0.06
    for x in masses:
        deviation = [abs(next(r for r in rows if r["N"] == N and r["mN"] == x and r["probe"] == "chi")["N_soft"] - x) for N in sizes]
        assert all(a > b for a, b in zip(deviation, deviation[1:])) and deviation[-1] < 0.08
        last = [r["N_soft"] for r in rows if r["N"] == sizes[-1] and r["mN"] == x]
        assert max(last) - min(last) < 0.12
    assert all(35 < r["N4_c2"] < 50 for r in rows if r["probe"] == "chi")
    return rows


if __name__ == "__main__":
    algebra = check_two_probe_algebra()
    print(f"two-probe algebra: {algebra} exact identities")
    entries = check_fourier_current_identity()
    print(f"Fourier current identity (10)-(12), linear order: {entries} matrix entries vanish identically")
    monomials, kernel_points = check_mass_response()
    print(f"mass response (3.1): {monomials} Grassmann monomials, polynomial identity in m; real kernel points of the test family: {kernel_points}")
    rows = check_tree_level()
    print("Gaussian thermal lattice, t = N/3, g^2 stripped:")
    print("   N    mN probe   Ward-res   N*soft     N*mu        A  delta/(c2 tau1)  N^4 c2   c1/c2")
    for r in rows:
        print(f"  {r['N']:2d} {r['mN']:5.1f} {r['probe']:5s}  {r['ward_residual']:8.1e} {r['N_soft']:8.5f} {r['N_mu']:8.5f} "
              f"{r['A']:8.5f} {r['delta_over_c2tau1']:12.4f} {r['N4_c2']:9.4f} {r['c1_over_c2']:8.4f}")
    certificate = {"two_probe_identities": algebra, "fourier_identity_entries": entries,
                   "mass_response_monomials": monomials, "mass_response_kernel_points": kernel_points,
                   "tree_level": rows}
    Path(__file__).with_name("b08_verification.json").write_text(json.dumps(certificate, indent=1) + "\n")
    print("wrote b08_verification.json")
