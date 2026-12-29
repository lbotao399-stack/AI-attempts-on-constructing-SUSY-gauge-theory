"""Pointwise inequality (3) of reduction.md against brute-force undivided coefficients.

Left side: ordered kets from bordered Pfaffians, |Pf| = sqrt|det|, with no inverse,
exact kernels allowed. Right side: the frames and norms of the proof. Also checks
the row identity (1) and the four-partner identity behind (6). Floating point.

    python -I -B check_reduction.py [seed] [models]
"""
import itertools
import sys

import numpy as np

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
models = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
rng = np.random.default_rng(seed)
J = np.array([[0, 1], [-1, 0]], complex)
nrm = np.linalg.norm


def quat():
    a = rng.normal(size=4)
    return np.array([[a[0] + 1j * a[1], a[2] + 1j * a[3]], [-a[2] + 1j * a[3], a[0] - 1j * a[1]]])


def rows(m, n, real):
    M = np.zeros((2 * m, 2 * n), complex)
    for i in range(m):
        for j in range(n):
            q = rng.normal() * np.eye(2) if real else quat()
            M[2 * i:2 * i + 2, 2 * j:2 * j + 2] = q * 10 ** rng.uniform(-1.5, 0)
    return M


def split(Bs, k, r):
    """Output rotation putting the kernel columns in the first k lines."""
    if k == 0:
        return np.zeros((0, Bs.shape[1]), complex), Bs
    Q, _ = np.linalg.qr(Bs[:, 2 * r:], mode='complete')
    X = Q.conj().T @ Bs
    return X[:2 * k], X[2 * k:]


def ih(G):
    e, Q = np.linalg.eigh(G)
    return (Q * e ** -.5) @ Q.conj().T


worst = roweq = foureq = 0.
bad = kern = done = 0
while done < models:
    r = int(rng.integers(1, 4))
    kP, kM = [(0, 0), (0, 0), (1, 0), (0, 1), (1, 1)][rng.integers(5)]
    oP, oM = int(rng.integers(max(1, kP), 3)), int(rng.integers(max(1, kM), 3))
    c = 10 ** rng.uniform(-2.5, -.05, r)
    if r > 1 and rng.random() < .3:
        c[1] = c[0]
    nP, nM, real = r + kP, r + kM, rng.random() < .3
    N = 2 * (nP + nM)
    C = np.zeros((N, N), complex)
    for j in range(r):
        a, b = slice(2 * j, 2 * j + 2), slice(2 * nP + 2 * j, 2 * nP + 2 * j + 2)
        C[a, b], C[b, a] = c[j] * J, -c[j] * J.T
    BP, BM = rows(oP, nP, real), rows(oM, nM, real)
    B = np.block([[BP, np.zeros((2 * oP, 2 * nM))], [np.zeros((2 * oM, 2 * nP)), BM]])
    f, w = rows(1, nP, real)[0], rows(1, nM, real)[0]
    F, W = np.concatenate([f, np.zeros(2 * nM)]), np.concatenate([np.zeros(2 * nP), w])

    def coef(L):
        M = np.array(L).reshape(-1, N)
        m = M.shape[0]
        if (N + m) % 2:
            return 0.
        return abs(np.linalg.det(np.block([[C, M.T], [-M, np.zeros((m, m))]]))) ** .5

    subs = [s for k in range(len(B) + 1) for s in itertools.combinations(range(len(B)), k)]

    def ket(L):
        return sum(coef(list(L) + [B[i] for i in s]) ** 2 for s in subs) ** .5

    Lam = ket([])
    if Lam < 1e-13:
        continue
    done += 1
    kern += kP + kM > 0
    hs = np.unique(c)

    def pr(v, h, off):
        o = np.zeros_like(v)
        for j in range(r):
            if c[j] == h:
                o[off + 2 * j:off + 2 * j + 2] = v[off + 2 * j:off + 2 * j + 2]
        return o

    lhs = sum(ket([pr(F, x, 0), pr(W, y, 2 * nP)]) for x in hs for y in hs)
    HP, hP = split(BP, kP, r)
    HM, hM = split(BM, kM, r)
    X, Xi = np.zeros((2 * nP, 2 * nM), complex), np.zeros((2 * nM, 2 * nP), complex)
    for j in range(r):
        s = slice(2 * j, 2 * j + 2)
        X[s, s], Xi[s, s] = J / c[j], np.linalg.inv(J / c[j])
    A = hP @ X @ hM.T
    DP, DM = ih(np.eye(len(A)) + A @ A.conj().T), ih(np.eye(A.shape[1]) + A.conj().T @ A)
    U, V = X @ hM.T @ DM, DP @ hP @ X
    R = X - X @ hM.T @ A.conj().T @ DP @ DP @ hP @ X
    tau = f[2 * r:] @ np.linalg.inv(HP[:, 2 * r:]) if kP else np.zeros(0)
    g = f - tau @ HP if kP else f
    z = g @ U
    xi = z @ A.conj().T @ DP @ hP + (tau @ HP if kP else 0)
    roweq = max(roweq, nrm((g @ R @ Xi + xi - f)[:2 * r]) / (1 + nrm(f)))
    two = sum(nrm(pr(f, x, 0) @ U) for x in hs) * sum(nrm(V @ pr(w, y, 0)) for y in hs)
    vac = nrm(w) * (nrm(g @ R) * (1 + nrm(hM) * nrm(V))
                    + (nrm(z) * nrm(hP) + nrm(tau) * nrm(HP)) * nrm(R[:2 * r, :2 * r]))
    q = lhs / (Lam * (two + vac))
    worst, bad = max(worst, q), bad + (q > 1 + 1e-6)

    # four partners of a low line pair: sum |ket|^2 = 2 Lam P(e,e') + 2 P(e) P(e')
    eP, eM = rows(1, r, real), rows(1, r, real)
    EP = np.hstack([eP, np.zeros((2, N - 2 * r))])
    EM = np.hstack([np.zeros((2, 2 * nP)), eM, np.zeros((2, 2 * kM))])
    lines = [s for k in range(oP + oM + 1) for s in itertools.combinations(range(oP + oM), k)]

    def P(L):
        return sum(coef(L + [B[2 * i + t] for i in s for t in (0, 1)]) for s in lines)

    four = sum(ket([x, y]) ** 2 for x in EP for y in EM)
    pair = P([*EP, *EM])
    rhs4 = 2 * Lam * pair + 2 * P([*EP]) * P([*EM])
    foureq = max(foureq, abs(four - rhs4) / rhs4)
    bad += four > 4 * Lam * pair * (1 + 1e-7)
print(f'seed {seed}: {done} models, {kern} with a kernel, violations {bad}, '
      f'largest left/right {worst:.4f}, row identity {roweq:.1e}, partner identity {foureq:.1e}')
sys.exit(1 if bad or roweq > 1e-6 or foureq > 1e-5 else 0)
