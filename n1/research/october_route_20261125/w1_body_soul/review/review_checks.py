"""Independent review checks for the W1 note (README.md, one directory up).

Run:  python3 -I -B review_checks.py      (numpy only; does not import the author's script)
Writes review_checks.json next to this file.  Finite checks, not proofs.

Conventions (taken from N15 section 1.3, rebuilt here):
  gamma_0 = s3 x 1, gamma_i = -s2 x s_i, C = s1 x eps, eps = i s2, gamma_5 = g0 g1 g2 g3, B = C gamma_5.
  Fermion index order ((site, colour), spin), spin fastest.
Grassmann algebra: dense arrays over bitmasks, psi_I = psi_{i1}...psi_{ip} (i1<...<ip).
Berezin integral over a generator set G: H with F = H * psi_{g1}...psi_{gm} + (lower in G), H written on the left.
Pfaffian: own pivoted Parlett-Reid, cross-checked against cofactor expansion and the Grassmann definition
Omega_A^{n/2}/(n/2)! = Pf(A) psi_1...psi_n.
"""

import itertools
import json
import math
import time
from pathlib import Path

import numpy as np

T0 = time.time()
# numpy 2.2 with Apple Accelerate raises spurious FP flags in matmul/slogdet for finite inputs
# (checked: a 300x300 standard normal A @ A warns); flags are silenced, finiteness is asserted instead (mx, pf, rec).
np.seterr(divide="ignore", over="ignore", invalid="ignore")
SEED = 771125
rng = np.random.default_rng(SEED)
OUT = {"seed": SEED, "numpy": np.__version__}
FAILS = []
NCHECK = [0]


def rec(sec, key, val, ok=None):
    if isinstance(val, (np.floating, np.integer)):
        val = val.item()
    OUT.setdefault(sec, {})[key] = val
    if isinstance(val, float) and not math.isfinite(val):
        ok = False
    if ok is not None:
        NCHECK[0] += 1
        if not ok:
            FAILS.append(f"{sec}:{key}={val}")


def mx(a):
    a = np.asarray(a)
    assert np.all(np.isfinite(a)), "non-finite residual"
    return float(np.max(np.abs(a))) if a.size else 0.0


# ------------------------------------------------------------------ spin matrices
s0 = np.eye(2, dtype=complex)
s1 = np.array([[0, 1], [1, 0]], dtype=complex)
s2 = np.array([[0, -1j], [1j, 0]])
s3 = np.array([[1, 0], [0, -1]], dtype=complex)
eps = 1j * s2
G = [np.kron(s3, s0)] + [-np.kron(s2, s) for s in (s1, s2, s3)]
C4 = np.kron(s1, eps)
G5 = G[0] @ G[1] @ G[2] @ G[3]
B4 = C4 @ G5
I4 = np.eye(4, dtype=complex)


# ------------------------------------------------------------------ Pfaffians
def pf_cof(A):
    n = A.shape[0]
    if n == 0:
        return 1.0 + 0j
    if n % 2:
        return 0j
    tot = 0j
    for j in range(1, n):
        if A[0, j] == 0:
            continue
        idx = [k for k in range(1, n) if k != j]
        tot += (-1) ** (j - 1) * A[0, j] * pf_cof(A[np.ix_(idx, idx)])
    return tot


def pf(A):
    A = np.array(A, dtype=complex)
    assert np.all(np.isfinite(A))
    A = (A - A.T) / 2  # exact antisymmetry (removes rounding asymmetry of computed inverses)
    n = A.shape[0]
    if n % 2:
        return 0j
    val = 1.0 + 0j
    for k in range(0, n - 1, 2):
        kp = k + 1 + int(np.argmax(np.abs(A[k + 1:, k])))
        if kp != k + 1:
            A[[k + 1, kp], :] = A[[kp, k + 1], :]
            A[:, [k + 1, kp]] = A[:, [kp, k + 1]]
            val = -val
        if A[k + 1, k] == 0:
            return 0j
        val *= A[k, k + 1]
        if k + 2 < n:
            tau = A[k, k + 2:] / A[k, k + 1]
            col = A[k + 2:, k + 1].copy()
            A[k + 2:, k + 2:] += np.outer(tau, col) - np.outer(col, tau)
    assert np.isfinite(val), "non-finite Pfaffian"
    return val


def rand_antisym(n, scale=1.0):
    X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return scale * (X - X.T) / 2


# ------------------------------------------------------------------ Grassmann algebra
class Grass:
    def __init__(self, n):
        self.n = n
        self.N = N = 1 << n
        ar = np.arange(N, dtype=np.int64)
        pc = np.zeros(N, dtype=np.int64)
        for b in range(n):
            pc += (ar >> b) & 1
        self.pc = pc
        PI, PJ = [], []
        for I in range(N):
            J = ar[(ar & I) == 0]
            PI.append(np.full(J.size, I, dtype=np.int64))
            PJ.append(J)
        PI = np.concatenate(PI)
        PJ = np.concatenate(PJ)
        cnt = np.zeros(PI.size, dtype=np.int64)
        for j in range(n):
            cnt += ((PJ >> j) & 1) * pc[PI >> (j + 1)]
        self.PI, self.PJ, self.PK = PI, PJ, PI | PJ
        self.S = (1 - 2 * (cnt & 1)).astype(float)

    def zero(self):
        return np.zeros(self.N, dtype=complex)

    def one(self):
        e = self.zero()
        e[0] = 1
        return e

    def gen(self, i):
        e = self.zero()
        e[1 << i] = 1
        return e

    def mul(self, a, b):
        nz = np.nonzero(a)[0]
        if nz.size <= 64:
            return self.mul_sparse(a, b, nz)
        return self.mul_full(a, b)

    def mul_full(self, a, b):
        w = a[self.PI] * b[self.PJ] * self.S
        return np.bincount(self.PK, w.real, self.N) + 1j * np.bincount(self.PK, w.imag, self.N)

    def mul_sparse(self, a, b, nz):
        out = self.zero()
        ar = np.arange(self.N, dtype=np.int64)
        for I in nz:
            I = int(I)
            J = ar[(ar & I) == 0]
            bJ = b[J]
            sel = bJ != 0
            J, bJ = J[sel], bJ[sel]
            cnt = np.zeros(J.size, dtype=np.int64)
            for i in range(self.n):
                if (I >> i) & 1:
                    cnt += self.pc[J & ((1 << i) - 1)]
            out[I | J] += a[I] * bJ * (1 - 2 * (cnt & 1))
        return out

    def word(self, idx):
        """psi_{idx[0]} psi_{idx[1]} ... by explicit products."""
        e = self.one()
        for i in idx:
            e = self.mul(e, self.gen(i))
        return e

    def quad(self, A, L):
        """Omega_A(zeta) = 1/2 sum A_ij zeta_i zeta_j, zeta_i = sum_k L[i,k] psi_k (L: m x n)."""
        K = L.T @ A @ L
        F = self.zero()
        n = self.n
        for a in range(n):
            for b in range(n):
                if a == b:
                    continue
                F[(1 << a) | (1 << b)] += 0.5 * K[a, b] * (1 if a < b else -1)
        return F

    def exp(self, X):
        x0 = X[0]
        Y = X.copy()
        Y[0] = 0
        out = self.one()
        term = self.one()
        for k in range(1, self.n + 2):
            term = self.mul(term, Y) / k
            if not np.any(term):
                break
            out = out + term
        return np.exp(x0) * out

    def log1(self, E):
        """log E for flat E = 1."""
        assert abs(E[0] - 1) < 1e-12
        Y = E.copy()
        Y[0] = 0
        out = self.zero()
        term = self.one()
        for k in range(1, self.n + 2):
            term = self.mul(term, Y)
            if not np.any(term):
                break
            out = out + ((-1) ** (k + 1) / k) * term
        return out

    def berezin(self, F, gens):
        Gm = 0
        for g in gens:
            Gm |= 1 << g
        A = np.arange(self.N, dtype=np.int64)
        A = A[(A & Gm) == 0]
        cnt = np.zeros(A.size, dtype=np.int64)
        for g in gens:
            cnt += self.pc[A >> (g + 1)]
        sign = 1 - 2 * (cnt & 1)
        H = self.zero()
        H[A] = F[A | Gm] * sign
        return H

    def sigma_sp(self, F, perm, sgn):
        """Substitution psi_i -> sgn[i] psi_{perm[i]} (signed permutation), algebra endomorphism."""
        out = self.zero()
        for K in np.nonzero(F)[0]:
            idx = [i for i in range(self.n) if (K >> i) & 1]
            img = [perm[i] for i in idx]
            s = 1.0
            for i in idx:
                s *= sgn[i]
            inv = sum(1 for x in range(len(img)) for y in range(x + 1, len(img)) if img[x] > img[y])
            m = 0
            for j in img:
                m |= 1 << j
            out[m] += F[K] * s * (-1) ** inv
        return out

    def subs_top(self, X):
        """sigma_X(psi_1...psi_n) for a general matrix X, by explicit products of linear forms."""
        e = self.one()
        for i in range(self.n):
            lin = self.zero()
            for j in range(self.n):
                lin[1 << j] = X[i, j]
            e = self.mul(e, lin)
        return e

    def norm_h(self, F, h):
        return float(np.sum(np.abs(F) * h ** self.pc))

    def parity(self, F):
        return F * (1 - 2 * (self.pc & 1))

    def rand_even(self, degs, nterms, gens=None):
        F = self.zero()
        gens = list(range(self.n)) if gens is None else list(gens)
        for _ in range(nterms):
            d = int(rng.choice(degs))
            idx = rng.choice(gens, size=d, replace=False)
            m = 0
            for i in idx:
                m |= 1 << int(i)
            F[m] += rng.normal() + 1j * rng.normal()
        return F


def signed_perm(Bm):
    n = Bm.shape[0]
    perm, sgn = [], []
    for i in range(n):
        nz = np.nonzero(np.abs(Bm[i]) > 1e-12)[0]
        assert len(nz) == 1
        perm.append(int(nz[0]))
        v = Bm[i, nz[0]]
        assert abs(v.imag) < 1e-12 and abs(abs(v.real) - 1) < 1e-12
        sgn.append(float(v.real))
    return perm, sgn


# =========================================================== 1. spin identities (R.0(a), R.1(c))
sec = "R0_spin"
rec(sec, "C real, C^T=-C, C^2=-1", mx(C4.imag) + mx(C4 + C4.T) + mx(C4 @ C4 + I4), mx(C4.imag) + mx(C4 + C4.T) + mx(C4 @ C4 + I4) == 0)
rec(sec, "Pf(C) cofactor", pf_cof(C4).real, abs(pf_cof(C4) + 1) < 1e-14)
rec(sec, "C g_mu C^-1 + g_mu^T", max(mx(C4 @ g @ np.linalg.inv(C4) + g.T) for g in G), max(mx(C4 @ g @ np.linalg.inv(C4) + g.T) for g in G) < 1e-15)
rec(sec, "C g5 - g5 C, B^T C B uses g5^T = g5", [mx(C4 @ G5 - G5 @ C4), mx(G5 - G5.T)], mx(C4 @ G5 - G5 @ C4) + mx(G5 - G5.T) == 0)
rec(sec, "g5 + s1 x 1", mx(G5 + np.kron(s1, s0)), mx(G5 + np.kron(s1, s0)) == 0)
rec(sec, "B + 1 x eps", mx(B4 + np.kron(s0, eps)), mx(B4 + np.kron(s0, eps)) == 0)
rec(sec, "B real, B^T B=1, B^2=-1", mx(B4.imag) + mx(B4.T @ B4 - I4) + mx(B4 @ B4 + I4), mx(B4.imag) + mx(B4.T @ B4 - I4) + mx(B4 @ B4 + I4) == 0)
rec(sec, "det B", np.linalg.det(B4).real, abs(np.linalg.det(B4) - 1) < 1e-14)
rec(sec, "B g B^-1 - conj g", max(mx(B4 @ g @ np.linalg.inv(B4) - g.conj()) for g in G), max(mx(B4 @ g @ np.linalg.inv(B4) - g.conj()) for g in G) < 1e-15)
rec(sec, "B^T C B - C", mx(B4.T @ C4 @ B4 - C4), mx(B4.T @ C4 @ B4 - C4) == 0)
# commutant of gamma's; solutions S of S g = conj(g) S
rows = [np.kron(np.eye(4), g.T) - np.kron(g, np.eye(4)) for g in G]  # vec(X g - g X) row-major
Mcomm = np.vstack([np.kron(np.eye(4), g.T) - np.kron(g, np.eye(4)) for g in G])
sv = np.linalg.svd(Mcomm, compute_uv=False)
rec(sec, "commutant dimension", int(np.sum(sv < 1e-10)), int(np.sum(sv < 1e-10)) == 1)
Mint = np.vstack([np.kron(np.eye(4), g.T) - np.kron(g.conj(), np.eye(4)) for g in G])
u, sv2, vh = np.linalg.svd(Mint)
null = vh[-1].conj().reshape(4, 4)
c = (null.ravel() @ B4.ravel().conj()) / (B4.ravel() @ B4.ravel().conj())
rec(sec, "intertwiner dimension (S g S^-1 = conj g)", int(np.sum(sv2 < 1e-10)), int(np.sum(sv2 < 1e-10)) == 1)
rec(sec, "intertwiner - c B", mx(null - c * B4), mx(null - c * B4) < 1e-12)
rec(sec, "S conj(S) + |c|^2 for S=cB", mx(null @ null.conj() + abs(c) ** 2 * I4), mx(null @ null.conj() + abs(c) ** 2 * I4) < 1e-12)

# =========================================================== 2. Pfaffian implementation checks
sec = "pfaffian"
g8 = Grass(8)
errs_cof, errs_def, errs_det = [], [], []
for n in (2, 4, 6, 8):
    for _ in range(5):
        A = rand_antisym(n)
        p1, p2 = pf(A), pf_cof(A)
        errs_cof.append(abs(p1 - p2) / max(1, abs(p2)))
        errs_det.append(abs(p1 ** 2 - np.linalg.det(A)) / max(1, abs(p1) ** 2))
        if n == 8:
            Om = g8.quad(A, np.eye(8))
            P = g8.one()
            for _k in range(4):
                P = g8.mul(P, Om)
            errs_def.append(abs(P[-1] / math.factorial(4) - p1) / max(1, abs(p1)))
rec(sec, "PR vs cofactor (rel)", max(errs_cof), max(errs_cof) < 1e-12)
rec(sec, "PR vs Grassmann definition n=8 (rel)", max(errs_def), max(errs_def) < 1e-12)
rec(sec, "Pf^2 - det (rel)", max(errs_det), max(errs_det) < 1e-12)

# =========================================================== 3. Wick-Pfaffian (S.1, S.2) via explicit Grassmann algebra
sec = "S1_S2_wick"
g12 = Grass(12)
for n, g_ in ((8, g8), (12, g12)):
    worst_all, worst_word, worstZ = 0.0, 0.0, 0.0
    for trial in range(4):
        A = rand_antisym(n) + 2.5 * np.kron(np.eye(n // 2), np.array([[0, 1], [-1, 0]]))
        E = g_.exp(-g_.quad(A, np.eye(n)))
        Z = g_.berezin(E, range(n))[0]
        worstZ = max(worstZ, abs(Z - (-1) ** (n // 2) * pf(A)) / abs(Z))
        S = np.linalg.inv(A)
        # all monomials: <psi_I> = Z^-1 * coefficient of top in psi_I E
        full = g_.N - 1
        for I in range(g_.N):
            idx = [i for i in range(n) if (I >> i) & 1]
            if n == 8 or trial < 2:
                mI = g_.berezin(g_.mul(g_.word(idx), E), range(n))[0] / Z
                ref = pf(S[np.ix_(idx, idx)]) if len(idx) % 2 == 0 else 0.0
                worst_all = max(worst_all, abs(mI - ref))
        # random ordered tuples with repetitions
        for _ in range(40):
            p = int(rng.integers(1, 7))
            tup = [int(x) for x in rng.integers(0, n, size=p)]
            mI = g_.berezin(g_.mul(g_.word(tup), E), range(n))[0] / Z
            ref = pf(S[np.ix_(tup, tup)]) if p % 2 == 0 else 0.0
            worst_word = max(worst_word, abs(mI - ref))
    rec(sec, f"n={n}: Z_A - (-1)^(n/2) Pf A (rel)", worstZ, worstZ < 1e-12)
    rec(sec, f"n={n}: max |<psi_I> - Pf S_II| (ordered I, sampled)", worst_all, worst_all < 1e-12)
    rec(sec, f"n={n}: max |<psi_tuple> - Pf S_tt| (arbitrary tuples)", worst_word, worst_word < 1e-12)
# n=2 explicit sign: A=[[0,a],[-a,0]]: <psi1 psi2> = -1/a
g2 = Grass(2)
a_ = 1.7
A2 = np.array([[0, a_], [-a_, 0]], dtype=complex)
E2 = g2.exp(-g2.quad(A2, np.eye(2)))
Z2 = g2.berezin(E2, [0, 1])[0]
m12 = g2.berezin(g2.mul(g2.word([0, 1]), E2), [0, 1])[0] / Z2
rec(sec, "n=2: Z=-a, <psi1 psi2>=-1/a", [Z2.real, m12.real], abs(Z2 + a_) < 1e-15 and abs(m12 + 1 / a_) < 1e-15)
# S.1 Gaussian with source: eta = gens 0..5, psi = gens 6..11 (eta before psi), and the reverse order
for order in ("eta_first", "psi_first"):
    eta = list(range(6)) if order == "eta_first" else list(range(6, 12))
    psi = list(range(6, 12)) if order == "eta_first" else list(range(6))
    worst = 0.0
    for _ in range(3):
        A = rand_antisym(6) + 2.0 * np.kron(np.eye(3), np.array([[0, 1], [-1, 0]]))
        Lpsi = np.zeros((6, 12))
        Leta = np.zeros((6, 12))
        for i in range(6):
            Lpsi[i, psi[i]] = 1
            Leta[i, eta[i]] = 1
        src = g12.zero()
        for i in range(6):
            src = src + g12.mul(g12.gen(psi[i]), g12.gen(eta[i]))
        lhs = g12.berezin(g12.exp(-g12.quad(A, Lpsi) + src), psi)
        ZA = (-1) ** 3 * pf(A)
        rhs = ZA * g12.exp(-g12.quad(np.linalg.inv(A), Leta))
        worst = max(worst, mx(lhs - rhs) / mx(rhs))
    rec(sec, f"S.1 source formula ({order}), rel", worst, worst < 1e-12)

# self-test: sparse product == dense product
_a = g12.rand_even([1, 2, 3], 10)
_b = g12.rand_even([0, 1, 2, 3, 4], 200)
rec(sec, "self-test sparse vs dense product", mx(g12.mul_sparse(_a, _b, np.nonzero(_a)[0]) - g12.mul_full(_a, _b)),
    mx(g12.mul_sparse(_a, _b, np.nonzero(_a)[0]) - g12.mul_full(_a, _b)) < 1e-12)

# =========================================================== 4. Gram bounds (S.3, S.4, S.5)
sec = "S3_S4_gram"
# 4a determinant Gram-Hadamard
worst = 0.0
for _ in range(3000):
    Nn, p = int(rng.integers(2, 9)), None
    p = int(rng.integers(1, Nn + 1))
    U = rng.normal(size=(Nn, p)) + 1j * rng.normal(size=(Nn, p))
    V = rng.normal(size=(Nn, p)) + 1j * rng.normal(size=(Nn, p))
    if rng.random() < 0.3:  # nearly parallel columns
        U[:, 1:] = U[:, :1] + 0.05 * U[:, 1:]
    Gm = U.conj().T @ V
    ratio = abs(np.linalg.det(Gm)) / np.prod(np.linalg.norm(U, axis=0) * np.linalg.norm(V, axis=0))
    worst = max(worst, ratio)
rec(sec, "max |det G| / prod |u||v|", worst, worst <= 1 + 1e-12)


def rand_nonnormal_M(n, gamma, Cn, Bn=None, nonnormal=5.0):
    """M with C M antisymmetric, Re M >= gamma (lambda_min = gamma), optionally B-real."""
    A0 = rand_antisym(n, nonnormal)
    # add a strongly non-normal piece: C^-1 (N - N^T) with N nilpotent upper triangular
    Nil = np.triu(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)), 1) * nonnormal
    A0 = A0 + (Cn @ Nil - (Cn @ Nil).T) / 2
    if Bn is not None:
        A0 = (A0 + Bn.T @ A0.conj() @ Bn) / 2
    M = np.linalg.inv(Cn) @ A0
    H = (M + M.conj().T) / 2
    lam = np.linalg.eigvalsh(H)[0]
    return M + (gamma - lam) * np.eye(n)


C12 = np.kron(np.eye(3), C4)
B12 = np.kron(np.eye(3), B4)
worst_col, worst_glob, worst_gam = 0.0, 0.0, 0.0
dep = []
for trial in range(12):
    gam = float(rng.uniform(0.05, 1.0))
    M = rand_nonnormal_M(12, gam, C12, B12 if trial % 2 else None, nonnormal=float(rng.choice([0.5, 5.0, 30.0])))
    A = C12 @ M
    assert mx(A + A.T) < 1e-9 * mx(A)
    Minv = np.linalg.inv(M)
    nrm = np.linalg.norm(Minv, 2)
    dep.append(np.linalg.norm(M @ M.conj().T - M.conj().T @ M) / np.linalg.norm(M) ** 2)
    S = np.linalg.inv(A)
    cols = np.linalg.norm(Minv @ np.linalg.inv(C12), axis=0)
    for I in range(1, 1 << 12):
        idx = [i for i in range(12) if (I >> i) & 1]
        if len(idx) % 2:
            continue
        v = abs(pf(S[np.ix_(idx, idx)]))
        worst_col = max(worst_col, v / np.prod(np.sqrt(cols[idx])))
        worst_glob = max(worst_glob, v / nrm ** (len(idx) / 2))
        worst_gam = max(worst_gam, v * gam ** (len(idx) / 2))
rec(sec, "n=12, 12 non-normal M, all 2048 even I: max |Pf S_II| / prod col^(1/2)", worst_col, worst_col <= 1 + 1e-10)
rec(sec, "max |Pf S_II| / ||M^-1||^(|I|/2)", worst_glob, worst_glob <= 1 + 1e-10)
rec(sec, "max |Pf S_II| * gamma^(|I|/2)", worst_gam, worst_gam <= 1 + 1e-10)
rec(sec, "departure from normality ||[M,M^+]||/||M||^2 (min,max)", [min(dep), max(dep)])
# larger n, random index sets, B-real and not
C48 = np.kron(np.eye(12), C4)
B48 = np.kron(np.eye(12), B4)
worst48 = 0.0
for trial in range(6):
    gam = float(rng.uniform(0.05, 0.5))
    M = rand_nonnormal_M(48, gam, C48, B48 if trial % 2 else None, nonnormal=10.0)
    S = np.linalg.inv(C48 @ M)
    nrm = np.linalg.norm(np.linalg.inv(M), 2)
    for _ in range(300):
        p = 2 * int(rng.integers(1, 9))
        idx = sorted(rng.choice(48, size=p, replace=False).tolist())
        worst48 = max(worst48, abs(pf(S[np.ix_(idx, idx)])) / nrm ** (p / 2))
rec(sec, "n=48 random I (|I|<=16): max |Pf S_II| / ||M^-1||^(|I|/2)", worst48, worst48 <= 1 + 1e-10)
# 4b S.5 expectation bound on Grassmann algebra (n=12)
sec = "S5_expectation"
worstF, worstW = 0.0, 0.0
for trial in range(4):
    gam = float(rng.uniform(0.3, 1.0))
    M = rand_nonnormal_M(12, gam, C12, B12, nonnormal=3.0)
    A = C12 @ M
    Gam = math.sqrt(np.linalg.norm(np.linalg.inv(M), 2))
    E = g12.exp(-g12.quad(A, np.eye(12)))
    Z = g12.berezin(E, range(12))[0]
    for _ in range(3):
        F = g12.rand_even([0, 2, 4, 6], 30)
        val = g12.berezin(g12.mul(E, F), range(12))[0] / Z
        worstF = max(worstF, abs(val) / g12.norm_h(F, Gam))
        W = g12.rand_even([2, 4], 25)
        W[0] = 0
        W *= 0.8 / g12.norm_h(W, Gam)
        ew = g12.berezin(g12.mul(E, g12.exp(-W)), range(12))[0] / Z
        worstW = max(worstW, abs(ew - 1) / (math.exp(g12.norm_h(W, Gam)) - 1))
rec(sec, "max |<F>_M| / |F|_Gamma", worstF, worstF <= 1 + 1e-10)
rec(sec, "max |<e^-W>-1| / (e^{|W|_Gamma}-1)", worstW, worstW <= 1 + 1e-10)
# N.1(i) submultiplicativity
worst = 0.0
for _ in range(10):
    F = g12.rand_even([0, 1, 2, 3, 4], 20)
    Gg = g12.rand_even([0, 1, 2, 3, 4], 20)
    h = float(rng.uniform(0.3, 2))
    worst = max(worst, g12.norm_h(g12.mul(F, Gg), h) / (g12.norm_h(F, h) * g12.norm_h(Gg, h)))
rec(sec, "N.1(i): max |FG|_h / (|F|_h |G|_h)", worst, worst <= 1 + 1e-12)

# =========================================================== 5. accretive Schur complement (C.5, C.6)
sec = "C5_C6_schur"


def herm(X):
    return (X + X.conj().T) / 2


def schur(Nm, n1):
    return Nm[n1:, n1:] - Nm[n1:, :n1] @ np.linalg.solve(Nm[:n1, :n1], Nm[:n1, n1:])


def c5_gap(Nm, n1):
    H = herm(Nm)
    return np.linalg.eigvalsh(herm(schur(Nm, n1)) - schur(H, n1))[0]


worst, worst_id, nH_indef = np.inf, 0.0, 0
for _ in range(4000):
    n1, n2 = int(rng.integers(1, 6)), int(rng.integers(1, 5))
    n = n1 + n2
    Nm = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) * rng.choice([0.3, 1, 5])
    H11 = herm(Nm)[:n1, :n1]
    shift = 0.01 - np.linalg.eigvalsh(H11)[0]
    Nm[:n1, :n1] += shift * np.eye(n1)
    H = herm(Nm)
    if np.linalg.eigvalsh(H)[0] < 0:
        nH_indef += 1
    gap = c5_gap(Nm, n1)
    worst = min(worst, gap / max(1, mx(Nm)))
    # identity Re Sigma - S_H = K^+ H11 K,  K = H11^-1 H12 - N11^-1 N12
    K = np.linalg.solve(H[:n1, :n1], H[:n1, n1:]) - np.linalg.solve(Nm[:n1, :n1], Nm[:n1, n1:])
    worst_id = max(worst_id, mx(herm(schur(Nm, n1)) - schur(H, n1) - K.conj().T @ H[:n1, :n1] @ K) / max(1, mx(Nm)) ** 3)
rec(sec, "C.5 random: min lambda_min(Re Sigma - S_H)/max(1,|N|)", worst, worst > -1e-10)
rec(sec, "C.5 random: samples with H indefinite (of 4000)", nH_indef)
rec(sec, "identity Re Sigma - S_H = K^+ H11 K (residual, scaled)", worst_id, worst_id < 1e-8)
# adversarial hill climbing on the normalised gap
best_overall = np.inf
for restart in range(4):
    n1, n2 = 3, 2
    n = n1 + n2
    X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))

    def obj(X):
        Y = X.copy()
        H11 = herm(Y)[:n1, :n1]
        Y[:n1, :n1] += (1e-3 - np.linalg.eigvalsh(H11)[0]) * np.eye(n1)
        R = herm(schur(Y, n1)) - schur(herm(Y), n1)
        return np.linalg.eigvalsh(R)[0] / max(1e-12, np.linalg.norm(R, 2) + 1e-6)

    f = obj(X)
    step = 0.5
    for it in range(2500):
        Xn = X + step * (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
        fn = obj(Xn)
        if fn < f:
            X, f = Xn, fn
        elif it % 200 == 199:
            step *= 0.7
    best_overall = min(best_overall, f)
rec(sec, "adversarial: min over search of lambda_min(R)/||R||", best_overall, best_overall > -1e-8)
# application form: D on fine space (Re D possibly indefinite), Q real with ||Q|| <= 1
worst_app, worst_var, worst_c6, rev_viol, n_indef = np.inf, 0.0, np.inf, 0.0, 0
for _ in range(1500):
    nf, nc = int(rng.integers(2, 9)), None
    nc = int(rng.integers(1, nf + 1))
    a = float(rng.choice([0.01, 0.3, 1.0, 5.0]))
    D = (rng.normal(size=(nf, nf)) + 1j * rng.normal(size=(nf, nf))) * rng.choice([0.2, 1, 4])
    Q = rng.normal(size=(nc, nf))
    Q /= np.linalg.norm(Q, 2) * rng.uniform(1, 2)
    lam = np.linalg.eigvalsh(herm(D) + a * Q.T @ Q)[0]
    D = D + (rng.uniform(1e-3, 0.5) - lam) * np.eye(nf)
    if np.linalg.eigvalsh(herm(D))[0] < 0:
        n_indef += 1
    M = D + a * Q.T @ Q
    Dp = a * np.eye(nc) - a ** 2 * Q @ np.linalg.solve(M, Q.T)
    sa = a * np.eye(nc) - a ** 2 * Q @ np.linalg.solve(herm(D) + a * Q.T @ Q, Q.T)
    gap = np.linalg.eigvalsh(herm(Dp) - sa)
    worst_app = min(worst_app, gap[0])
    rev_viol = max(rev_viol, gap[-1])
    # variational formula for one random chi
    chi = rng.normal(size=nc) + 1j * rng.normal(size=nc)
    Hd = herm(D)
    phi = np.linalg.solve(Hd + a * Q.T @ Q, a * Q.T @ chi)
    val = (phi.conj() @ Hd @ phi + a * np.linalg.norm(chi - Q @ phi) ** 2).real
    for _k in range(20):
        ph2 = phi + 0.1 * (rng.normal(size=nf) + 1j * rng.normal(size=nf))
        assert (ph2.conj() @ Hd @ ph2 + a * np.linalg.norm(chi - Q @ ph2) ** 2).real >= val - 1e-9
    worst_var = max(worst_var, abs(val - (chi.conj() @ sa @ chi).real) / max(1, abs(val)))
    # C.6 when Re D >= delta > 0
    dl = np.linalg.eigvalsh(Hd)[0]
    if dl > 0:
        worst_c6 = min(worst_c6, np.linalg.eigvalsh(herm(Dp))[0] - a * dl / (a + dl))
rec(sec, "application: min lambda_min(Re D' - s_a(Re D))", worst_app, worst_app > -1e-10)
rec(sec, "application: samples with Re D indefinite (of 1500)", n_indef)
rec(sec, "control: max lambda_max(Re D' - s_a(Re D)) (reverse inequality fails if > 0)", rev_viol, rev_viol > 1e-3)
rec(sec, "variational formula for s_a (rel)", worst_var, worst_var < 1e-10)
rec(sec, "C.6: min lambda_min(Re D') - a delta/(a+delta)", worst_c6, worst_c6 > -1e-10)
# known inequality Re(M^-1) <= (Re M)^-1 for accretive M, and failure of the reverse
w1, w2 = -np.inf, -np.inf
for _ in range(500):
    n = int(rng.integers(2, 7))
    Mm = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Mm += (0.1 - np.linalg.eigvalsh(herm(Mm))[0]) * np.eye(n)
    d = np.linalg.eigvalsh(np.linalg.inv(herm(Mm)) - herm(np.linalg.inv(Mm)))
    w1 = max(w1, -d[0])
    w2 = max(w2, d[-1])
rec(sec, "Re(M^-1) <= (Re M)^-1: max violation", w1, w1 < 1e-9)
rec(sec, "reverse Re(M^-1) >= (Re M)^-1: max violation (control)", w2, w2 > 1e-3)

# =========================================================== 6. J map and reality (R.1-R.5)
sec = "R1_R5_reality"
perm12, sgn12 = signed_perm(B12)
rec(sec, "B_Lambda signed permutation; per quadruple (B psi)_1..4", [f"{sgn12[i]:+.0f} psi_{perm12[i] + 1}" for i in range(4)])


def J12(F):
    return g12.sigma_sp(F.conj(), perm12, sgn12)


def Jt12(F):
    """order-reversing variant: J composed with reversal tau(psi_I) = (-1)^{p(p-1)/2} psi_I"""
    p = g12.pc
    return J12(F * (-1.0) ** (p * (p - 1) // 2))


worst_mult, worst_anti_ok, worst_anti_bad, worstJ2, worstJ2id = 0.0, 0.0, 0.0, 0.0, 0.0
for _ in range(4):
    F = g12.rand_even([0, 1, 2, 3, 4, 5], 30)
    Gg = g12.rand_even([0, 1, 2, 3, 4, 5], 30)
    FG = g12.mul(F, Gg)
    worst_mult = max(worst_mult, mx(J12(FG) - g12.mul(J12(F), J12(Gg))) / mx(FG))
    worst_anti_ok = max(worst_anti_ok, mx(Jt12(FG) - g12.mul(Jt12(Gg), Jt12(F))) / mx(FG))
    worst_anti_bad = max(worst_anti_bad, mx(Jt12(FG) - g12.mul(Jt12(F), Jt12(Gg))) / mx(FG))
    worstJ2 = max(worstJ2, mx(J12(J12(F)) - g12.parity(F)))
    worstJ2id = max(worstJ2id, mx(J12(J12(F)) - F))
rec(sec, "J(FG)-J(F)J(G) rel", worst_mult, worst_mult < 1e-14)
rec(sec, "Jtilde(FG)-Jtilde(G)Jtilde(F) rel", worst_anti_ok, worst_anti_ok < 1e-14)
rec(sec, "Jtilde(FG)-Jtilde(F)Jtilde(G) rel (control, nonzero)", worst_anti_bad, worst_anti_bad > 1e-3)
rec(sec, "J^2 F - P F", worstJ2, worstJ2 < 1e-14)
rec(sec, "J^2 F - F (control, nonzero)", worstJ2id, worstJ2id > 1e-3)
# J(Omega_A) = Omega_{B^T conj(A) B}
worst = 0.0
for _ in range(3):
    A = rng.normal(size=(12, 12)) + 1j * rng.normal(size=(12, 12))
    worst = max(worst, mx(J12(g12.quad(A, np.eye(12))) - g12.quad(B12.T @ A.conj() @ B12, np.eye(12))))
rec(sec, "J(Omega_A) - Omega_{B^T conj A B}", worst, worst < 1e-14)
# odd J-invariant elements vanish: dimension of fixed space of J on odd part = 0
Fodd = g12.rand_even([1, 3, 5], 40)
proj = (Fodd + J12(Fodd)) / 2
rec(sec, "odd F: J((F+JF)/2) - (F+JF)/2 (nonzero: no odd fixed points of this form)", mx(J12(proj) - proj), mx(J12(proj) - proj) > 1e-3)
# top monomial: sigma_B(psi_top) = det(B_Lambda) psi_top, general-matrix route
top = g12.subs_top(B12.real)
rec(sec, "sigma_B(psi_top) coefficient (= det B_Lambda)", top[-1].real, abs(top[-1] - 1) < 1e-14 and mx(top[:-1]) == 0)
rec(sec, "det B_Lambda (numpy)", np.linalg.det(B12).real, abs(np.linalg.det(B12) - 1) < 1e-12)
# R.3(a)
worst = 0.0
for _ in range(5):
    F = g12.rand_even([0, 2, 4, 6, 8, 10, 12], 40)
    worst = max(worst, abs(g12.berezin(J12(F), range(12))[0] - np.conj(g12.berezin(F, range(12))[0])))
rec(sec, "R.3(a): int J(F) - conj int F", worst, worst < 1e-14)
# R.3(b): chi = gens 0..3 (B4), psi = gens 4..11 (1_2 x B4); chi first
Bj = np.kron(np.eye(3), B4)
permj, sgnj = signed_perm(Bj)


def Jj(F):
    return g12.sigma_sp(F.conj(), permj, sgnj)


worst = 0.0
for _ in range(5):
    F = g12.rand_even([0, 2, 4, 6, 8, 10, 12], 60)
    lhs = g12.berezin(Jj(F), range(4, 12))
    rhs = Jj(g12.berezin(F, range(4, 12)))
    worst = max(worst, mx(lhs - rhs))
rec(sec, "R.3(b): int dpsi J(F) - J(int dpsi F)", worst, worst < 1e-14)
# reality of <e^{-W}>_M: B-real M, J-invariant W, with controls
Mlist = []
for _ in range(3):
    Mlist.append(("random B-real", rand_nonnormal_M(12, float(rng.uniform(0.2, 1.0)), C12, B12, nonnormal=2.0)))


def su2():
    q = rng.normal(size=4)
    q /= np.linalg.norm(q)
    return q[0] * s0 + 1j * (q[1] * s1 + q[2] * s2 + q[3] * s3)


def Ad(u):
    P = (s1, s2, s3)
    return np.array([[0.5 * np.trace(P[a] @ u @ P[b] @ u.conj().T) for b in range(3)] for a in range(3)]).real


def DW_onesite(m, Ws):
    D = (m + 4) * np.eye(12, dtype=complex)
    for mu in range(4):
        T = np.kron(Ws[mu], I4)
        D -= 0.5 * (np.kron(Ws[mu], I4 - G[mu]) + np.kron(Ws[mu].T, I4 + G[mu]))
    return D


Ws = [Ad(su2()) * (-1 if mu == 0 else 1) for mu in range(4)]
R3 = rng.normal(size=(3, 3))
R3 /= np.linalg.norm(R3, 2)
Mdw = DW_onesite(0.1, Ws) + 0.7 * np.kron(R3.T @ R3, I4)
Mlist.append(("one-site D_W(0.1)+a Q^TQ, seam", Mdw))
rec(sec, "one-site D_W: CD antisym, conj D - B D B^-1, D^+ - g5 D g5",
    [mx(C12 @ Mdw + (C12 @ Mdw).T), mx(Mdw.conj() - B12 @ Mdw @ np.linalg.inv(B12)),
     mx(Mdw.conj().T - np.kron(np.eye(3), G5) @ Mdw @ np.kron(np.eye(3), G5))],
    mx(C12 @ Mdw + (C12 @ Mdw).T) < 1e-13 and mx(Mdw.conj() - B12 @ Mdw @ np.linalg.inv(B12)) < 1e-13)
rows_ = []
for label, M in Mlist:
    A = C12 @ M
    E = g12.exp(-g12.quad(A, np.eye(12)))
    Z = g12.berezin(E, range(12))[0]
    W0 = g12.rand_even([2, 4, 6], 40)
    W0[0] = 0
    W = (W0 + J12(W0)) / 2
    Gam = math.sqrt(np.linalg.norm(np.linalg.inv(M), 2))
    W *= 1.0 / g12.norm_h(W, Gam)
    W0 *= 1.0 / g12.norm_h(W0, Gam)
    ew = g12.berezin(g12.mul(E, g12.exp(-W)), range(12))[0] / Z
    ew0 = g12.berezin(g12.mul(E, g12.exp(-W0)), range(12))[0] / Z
    # control: non-B-real M with invariant W
    Mbad = rand_nonnormal_M(12, 0.5, C12, None, nonnormal=2.0)
    Eb = g12.exp(-g12.quad(C12 @ Mbad, np.eye(12)))
    ewb = g12.berezin(g12.mul(Eb, g12.exp(-W)), range(12))[0] / g12.berezin(Eb, range(12))[0]
    # log/exp stay in the class
    Ew = g12.exp(-W)
    Lw = g12.log1(Ew)
    rows_.append({"M": label, "Z imag/abs": abs(Z.imag) / abs(Z), "<e^-W> (|W|_Gamma=1)": [ew.real, ew.imag],
                  "J W - W": mx(J12(W) - W), "control W0 not invariant: imag/abs": abs(ew0.imag) / abs(ew0),
                  "control M not B-real: imag/abs": abs(ewb.imag) / abs(ewb),
                  "log e^-W + W": mx(Lw + W), "J log - log": mx(J12(Lw) - Lw)})
    ok = (abs(ew.imag) / abs(ew) < 1e-13 and abs(Z.imag) / abs(Z) < 1e-13 and abs(ew0.imag) / abs(ew0) > 1e-6
          and abs(ewb.imag) / abs(ewb) > 1e-6 and mx(J12(Lw) - Lw) < 1e-12)
    rec(sec, f"reality row {len(rows_)}", rows_[-1], ok)

# =========================================================== 7. S.6 counterexample (colour 1, V sites)
sec = "S6_counterexample"
res = []
for V, mu, w in ((1, 1.0, 0.2), (2, 1.0, 0.2), (3, 1.0, 0.2), (3, 0.7, 0.15)):
    n = 4 * V
    gV = {4: Grass(4), 8: g8, 12: g12}[n]
    CV = np.kron(np.eye(V), C4)
    BV = np.kron(np.eye(V), B4)
    pV, sV = signed_perm(BV)
    E = gV.exp(-gV.quad(mu * CV, np.eye(n)))
    Z = gV.berezin(E, range(n))[0]
    Wc = gV.zero()
    for x in range(V):
        Wc[0b1111 << (4 * x)] = w
    JW = gV.sigma_sp(Wc.conj(), pV, sV)
    ew = gV.berezin(gV.mul(E, gV.exp(-Wc)), range(n))[0] / Z
    Gam = mu ** -0.5
    res.append({"V": V, "mu": mu, "w": w, "<e^-W>": ew.real, "closed form (1+w/mu^2)^V": (1 + w / mu ** 2) ** V,
                "|W|_Gamma": gV.norm_h(Wc, Gam), "rooted norm": w * Gam ** 4, "JW-W": mx(JW - Wc),
                "|<e^-W>-1|": abs(ew - 1), "rooted bound e^{rooted}-1": math.exp(w * Gam ** 4) - 1})
    rec(sec, f"V={V} mu={mu}", res[-1], abs(ew - (1 + w / mu ** 2) ** V) < 1e-13 and mx(JW - Wc) == 0)
rec(sec, "V=4,mu=1,w=0.2 closed form |<e^-W>-1| vs rooted bound", [1.2 ** 4 - 1, math.exp(0.2) - 1], 1.2 ** 4 - 1 > 1)

# (S') is sufficient, not the weakest: g(t) = <e^{-tW}> may vanish inside (0,1) while g(1) > 0
V, mu, w = 2, 1.0, -2.0
CV = np.kron(np.eye(V), C4)
E = g8.exp(-g8.quad(mu * CV, np.eye(8)))
Z = g8.berezin(E, range(8))[0]
Wc = g8.zero()
for x in range(V):
    Wc[0b1111 << (4 * x)] = w
gt = [(g8.berezin(g8.mul(E, g8.exp(-t * Wc)), range(8))[0] / Z).real for t in (0.0, 0.25, 0.5, 0.75, 1.0)]
rec(sec, "V=2, mu=1, w=-2: g(t)=<e^{-tW}> at t=0,1/4,1/2,3/4,1 (closed form (1-2t)^2)", gt,
    abs(gt[2]) < 1e-14 and abs(gt[4] - 1) < 1e-14)

# =========================================================== 8. S.9 Pfaffian ratio positivity
sec = "S9_pfaffian_ratio"
rows9 = []
for n in (12, 24, 48, 96):
    Cn = np.kron(np.eye(n // 4), C4)
    Bn = np.kron(np.eye(n // 4), B4)
    for trial in range(3):
        gam = float(rng.uniform(0.05, 1.0))
        M = rand_nonnormal_M(n, gam, Cn, Bn, nonnormal=float(rng.choice([1.0, 10.0])))
        r = pf(Cn @ M) / pf(Cn)
        sgn_, ld = np.linalg.slogdet(M)
        Mb = rand_nonnormal_M(n, gam, Cn, None, nonnormal=1.0)
        rb = pf(Cn @ Mb) / pf(Cn)
        # homotopy p(t) real
        ts = np.linspace(0, 1, 11)
        pim = max(abs((pf(Cn @ ((1 - t) * np.eye(n) + t * M)) / pf(Cn)).imag) /
                  abs(pf(Cn @ ((1 - t) * np.eye(n) + t * M)) / pf(Cn)) for t in ts)
        lo = (n / 2) * math.log(gam)
        hi = (n / 2) * math.log(np.linalg.norm(M, 2))
        row = {"n": n, "gamma": gam, "ratio phase-1": abs(r / abs(r) - 1), "log ratio - logdet/2": abs(math.log(abs(r)) - ld / 2),
               "det M phase": abs(sgn_ - 1), "homotopy max imag/abs": pim,
               "bounds lo<=log<=hi": [lo <= math.log(abs(r)) + 1e-9, math.log(abs(r)) <= hi + 1e-9],
               "control non-B-real phase-1": abs(rb / abs(rb) - 1)}
        rows9.append(row)
        rec(sec, f"n={n} trial {trial}", row, row["ratio phase-1"] < 1e-9 and row["log ratio - logdet/2"] < 1e-8 and all(row["bounds lo<=log<=hi"]))
rec(sec, "Pf(C_Lambda) for |Lambda|=1,2,3 (3 colours)", [pf(np.kron(np.eye(3 * L), C4)).real for L in (1, 2, 3)],
    [round(pf(np.kron(np.eye(3 * L), C4)).real) for L in (1, 2, 3)] == [-1, 1, -1])

# =========================================================== 9. composition C.1, C.2
sec = "C1_C2_composition"
Cc = C4
# (i) chi 0..3, eta 4..7, psi 8..11, scalar colour maps
worst, worstn = 0.0, 0.0
for _ in range(3):
    a = float(rng.uniform(0.3, 2.0))
    P = float(rng.normal())
    Qs = float(rng.normal())
    al = float(rng.uniform(0.3, 2.0))
    Lchi = np.zeros((4, 12)); Leta = np.zeros((4, 12)); Lpsi = np.zeros((4, 12))
    for i in range(4):
        Lchi[i, i] = 1; Leta[i, 4 + i] = 1; Lpsi[i, 8 + i] = 1
    K1 = g12.exp(-g12.quad(a * al * Cc, Leta - P * Lpsi)) / pf(a * al * Cc)
    K2 = g12.exp(-g12.quad(a * Cc, Lchi - Qs * Leta)) / pf(a * Cc)
    lhs = g12.berezin(g12.mul(K2, K1), range(4, 8))
    alp = 1.0 / (1.0 + Qs ** 2 / al)
    rhs = g12.exp(-g12.quad(a * alp * Cc, Lchi - Qs * P * Lpsi)) / pf(a * alp * Cc)
    worst = max(worst, mx(lhs - rhs) / mx(rhs))
    worstn = max(worstn, mx(g12.berezin(lhs, range(4)) - g12.one()))
rec(sec, "C.1 scalar case: int deta K2 K1 - formula (rel)", worst, worst < 1e-12)
rec(sec, "C.1: int dchi of composed kernel - 1", worstn, worstn < 1e-12)
# (ii) chi 0..3 (1 site), eta 4..11 (2 sites), A 2x2 SPD, Q 1x2
worst = 0.0
for _ in range(3):
    a = float(rng.uniform(0.3, 2.0))
    X = rng.normal(size=(2, 2))
    Acol = X @ X.T + 0.3 * np.eye(2)
    q = rng.normal(size=(1, 2))
    Ceta = np.kron(np.eye(2), C4)
    Aeta = np.kron(Acol, I4)
    Q8 = np.kron(q, I4)
    Lchi = np.zeros((4, 12)); Leta = np.zeros((8, 12))
    for i in range(4):
        Lchi[i, i] = 1
    for i in range(8):
        Leta[i, 4 + i] = 1
    K1 = g12.exp(-g12.quad(a * Ceta @ Aeta, Leta)) / pf(a * Ceta @ Aeta)
    K2 = g12.exp(-g12.quad(a * C4, Lchi - Q8 @ Leta)) / pf(a * C4)
    lhs = g12.berezin(g12.mul(K2, K1), range(4, 12))
    alp = 1.0 / (1.0 + (q @ np.linalg.inv(Acol) @ q.T)[0, 0])
    rhs = g12.exp(-g12.quad(a * alp * C4, Lchi)) / pf(a * alp * C4)
    worst = max(worst, mx(lhs - rhs) / mx(rhs))
rec(sec, "C.1 matrix A, 1x2 Q: formula (rel)", worst, worst < 1e-12)
# (iii) recursion and 1/j <= A_j <= 1, Pf(a C A) formula
worst_lo, worst_hi, worst_unroll, worst_pf = np.inf, np.inf, 0.0, 0.0
for _ in range(300):
    j = int(rng.integers(1, 6))
    dims = sorted(rng.integers(1, 7, size=j + 1).tolist(), reverse=True)
    Qs_ = []
    for i in range(1, j + 1):
        Qi = rng.normal(size=(dims[i], dims[i - 1]))
        Qi /= np.linalg.norm(Qi, 2) * rng.uniform(1, 1.5)
        Qs_.append(Qi)
    Ainv = np.eye(dims[1])
    for i in range(2, j + 1):
        Ainv = np.eye(dims[i]) + Qs_[i - 1] @ Ainv @ Qs_[i - 1].T
    S_ = np.zeros((dims[j], dims[j]))
    for i in range(1, j + 1):
        Qji = np.eye(dims[j])
        for l in range(j, i, -1):
            Qji = Qji @ Qs_[l - 1]
        S_ += Qji @ Qji.T
    worst_unroll = max(worst_unroll, mx(Ainv - S_))
    Aj = np.linalg.inv(Ainv)
    ev = np.linalg.eigvalsh(Aj)
    worst_lo = min(worst_lo, ev[0] - 1 / j)
    worst_hi = min(worst_hi, 1 - ev[-1])
    if dims[j] <= 3:
        a = float(rng.uniform(0.2, 3))
        Cn = np.kron(np.eye(dims[j]), C4)
        lhs = pf(a * Cn @ np.kron(Aj, I4))
        rhs = a ** (2 * dims[j]) * np.linalg.det(Aj) ** 2 * pf(Cn)
        worst_pf = max(worst_pf, abs(lhs - rhs) / abs(rhs))
rec(sec, "unrolled A_j^-1 = sum Q_{j,i} Q_{j,i}^T", worst_unroll, worst_unroll < 1e-12)
rec(sec, "min lambda_min(A_j) - 1/j", worst_lo, worst_lo > -1e-12)
rec(sec, "min 1 - lambda_max(A_j)", worst_hi, worst_hi > -1e-12)
rec(sec, "Pf(a C A_j) - a^{n/2} det(A_col)^2 Pf C (rel)", worst_pf, worst_pf < 1e-12)

# =========================================================== 10. exact step on a toy pair (P, C.4 body formula, R_k for W=0)
sec = "P_step_toy"
# chi = gens 0..3 (coarse site), psi = gens 4..11 (two fine sites), colour 1
Cf = np.kron(np.eye(2), C4)
Bf = np.kron(np.eye(2), B4)
Bjt = np.kron(np.eye(3), B4)
pj, sj = signed_perm(Bjt)
Lchi = np.zeros((4, 12)); Lpsi = np.zeros((8, 12))
for i in range(4):
    Lchi[i, i] = 1
for i in range(8):
    Lpsi[i, 4 + i] = 1
rows_p = []
for trial in range(4):
    a = float(rng.choice([0.5, 1.0, 2.0]))
    q = rng.normal(size=(1, 2))
    q /= np.linalg.norm(q) * rng.uniform(1, 1.3)
    Q8 = np.kron(q, I4)
    gam = float(rng.uniform(0.1, 1.0))
    Mt = rand_nonnormal_M(8, gam, Cf, Bf, nonnormal=1.5)
    D = Mt - a * Q8.T @ Q8
    rho = float(rng.uniform(0.5, 2))
    W0 = g12.rand_even([4, 6], 15, gens=range(4, 12))
    W = (W0 + Jj(W0)) / 2
    Gam = math.sqrt(np.linalg.norm(np.linalg.inv(Mt), 2))
    W *= 0.4 / g12.norm_h(W, Gam)
    Zk = rho * g12.exp(-g12.quad(Cf @ D, Lpsi) - W)
    K = g12.exp(-g12.quad(a * C4, Lchi - Q8 @ Lpsi)) / pf(a * C4)
    Y = g12.berezin(g12.mul(K, Zk), range(4, 12))
    # <e^-W>_M on psi
    E = g12.exp(-g12.quad(Cf @ Mt, Lpsi))
    ZM = g12.berezin(E, range(4, 12))[0]
    ew = g12.berezin(g12.mul(E, g12.exp(-W)), range(4, 12))[0] / ZM
    pred = rho * pf(Cf @ Mt) / pf(a * C4) * ew
    sgn_toy = pf(Cf) / pf(a * C4)
    # W = 0: R = e^{-Omega_{C D'}}
    Y0 = g12.berezin(g12.mul(K, rho * g12.exp(-g12.quad(Cf @ D, Lpsi))), range(4, 12))
    Dp = a * I4 - a ** 2 * Q8 @ np.linalg.solve(Mt, Q8.T)
    R0 = g12.exp(-g12.quad(C4 @ Dp, Lchi))
    gap = np.linalg.eigvalsh(herm(Dp) - (a * I4 - a ** 2 * Q8 @ np.linalg.solve(herm(D) + a * Q8.T @ Q8, Q8.T)))[0]
    row = {"flat Y - rho Pf(C_f M)/Pf(aC_c) <e^-W> (rel)": abs(Y[0] - pred) / abs(pred),
           "int dchi K - 1": mx(g12.berezin(K, range(4)) - g12.one()),
           "int dchi Y - int dpsi Z (rel)": abs(g12.berezin(Y, range(4))[0] - g12.berezin(Zk, range(4, 12))[0]) / abs(Y[0]),
           "J Y - Y (rel)": mx(Jj(Y) - Y) / mx(Y), "<e^-W> imag": abs(ew.imag),
           "Pf(C_f)/Pf(aC_c) in this toy (|Lf|-|Lc|=1, colour 1)": sgn_toy.real,
           "W=0: Y/flatY - e^{-Omega_{CD'}}": mx(Y0 / Y0[0] - R0),
           "C.5 gap lambda_min(Re D' - s_a)": gap}
    rows_p.append(row)
    rec(sec, f"trial {trial}", row, row["flat Y - rho Pf(C_f M)/Pf(aC_c) <e^-W> (rel)"] < 1e-12 and row["J Y - Y (rel)"] < 1e-13
        and row["W=0: Y/flatY - e^{-Omega_{CD'}}"] < 1e-12 and gap > -1e-12 and row["int dchi K - 1"] < 1e-14)

# =========================================================== 10b. two sub-steps with W != 0: C.3, C.4, canonical split, one-shot
sec = "C3_C4_two_substeps"
# chi = gens 0..3, eta = gens 4..7, psi = gens 8..11, colour 1, one site per level
Lc = np.zeros((4, 12)); Le = np.zeros((4, 12)); Lp = np.zeros((4, 12))
for i in range(4):
    Lc[i, i] = 1; Le[i, 4 + i] = 1; Lp[i, 8 + i] = 1


def canonical_split(Zel, gens):
    rho = Zel[0]
    Lg = -g12.log1(Zel / rho)
    A = np.zeros((4, 4), dtype=complex)
    for x in range(4):
        for y in range(x + 1, 4):
            A[x, y] = Lg[(1 << gens[x]) | (1 << gens[y])]
            A[y, x] = -A[x, y]
    D = np.linalg.inv(C4) @ A
    Wr = Lg.copy()
    for x in range(4):
        for y in range(x + 1, 4):
            Wr[(1 << gens[x]) | (1 << gens[y])] = 0
    return rho, D, Wr


def gauss_avg(M, Wr, L, gens):
    E = g12.exp(-g12.quad(C4 @ M, L))
    Zm = g12.berezin(E, gens)[0]
    return g12.berezin(g12.mul(E, g12.exp(-Wr)), gens)[0] / Zm


for trial in range(4):
    a = float(rng.choice([0.5, 1.0, 2.0]))
    q1, q2 = float(rng.uniform(-1, 1)), float(rng.uniform(-1, 1))
    gam = float(rng.uniform(0.2, 1.0))
    M1 = rand_nonnormal_M(4, gam, C4, B4, nonnormal=1.0)
    D0 = M1 - a * q1 ** 2 * np.eye(4)
    w = float(rng.uniform(-0.5, 0.5))
    W0 = g12.zero()
    W0[0b1111 << 8] = w
    rho0 = float(rng.uniform(0.5, 2))
    Z0 = rho0 * g12.exp(-g12.quad(C4 @ D0, Lp) - W0)
    K1 = g12.exp(-g12.quad(a * C4, Le - q1 * Lp)) / pf(a * C4)
    K2 = g12.exp(-g12.quad(a * C4, Lc - q2 * Le)) / pf(a * C4)
    Z1 = g12.berezin(g12.mul(K1, Z0), range(8, 12))
    Z2 = g12.berezin(g12.mul(K2, Z1), range(4, 8))
    f1 = pf(C4 @ M1) / pf(a * C4) * gauss_avg(M1, W0, Lp, range(8, 12))
    rho1, D1, W1 = canonical_split(Z1, [4, 5, 6, 7])
    M2 = D1 + a * q2 ** 2 * np.eye(4)
    lam2 = np.linalg.eigvalsh(herm(M2))[0]
    f2 = pf(C4 @ M2) / pf(a * C4) * gauss_avg(M2, W1, Le, range(4, 8))
    # one-shot
    Kb = g12.berezin(g12.mul(K2, K1), range(4, 8))
    A2 = 1.0 / (1.0 + q2 ** 2)
    Kform = g12.exp(-g12.quad(a * A2 * C4, Lc - q2 * q1 * Lp)) / pf(a * A2 * C4)
    Zb = g12.berezin(g12.mul(Kb, Z0), range(8, 12))
    Mb = D0 + a * (q1 * q2) ** 2 * A2 * np.eye(4)
    fb = pf(C4 @ Mb) / pf(a * A2 * C4) * gauss_avg(Mb, W0, Lp, range(8, 12))
    row = {"a": a, "q1": q1, "q2": q2, "w": w, "rho1 - rho0 f1 (rel)": abs(rho1 - rho0 * f1) / abs(rho1),
           "flat Z2 - rho1 f2 (rel)": abs(Z2[0] - rho1 * f2) / abs(Z2[0]),
           "conj D1 - B D1 B^-1": mx(D1.conj() - B4 @ D1 @ B4.T), "J W1 - W1": mx(Jj(W1) - W1),
           "lambda_min Re M2": lam2, "f1, f2 (real parts)": [f1.real, f2.real], "Im f1, Im f2": [abs(f1.imag), abs(f2.imag)],
           "K2*K1 composed - C.2 formula (rel)": mx(Kb - Kform) / mx(Kform),
           "sequential - one-shot (rel)": mx(Z2 - Zb) / mx(Zb), "flat Z2 - rho0 fbold (rel)": abs(Z2[0] - rho0 * fb) / abs(Z2[0]),
           "f1 f2 - fbold (rel)": abs(f1 * f2 - fb) / abs(fb)}
    ok = (row["rho1 - rho0 f1 (rel)"] < 1e-12 and row["flat Z2 - rho1 f2 (rel)"] < 1e-12 and row["conj D1 - B D1 B^-1"] < 1e-12
          and row["K2*K1 composed - C.2 formula (rel)"] < 1e-12 and row["sequential - one-shot (rel)"] < 1e-12
          and row["f1 f2 - fbold (rel)"] < 1e-12 and max(row["Im f1, Im f2"]) < 1e-12)
    rec(sec, f"trial {trial}", row, ok)

# =========================================================== 11. lattice checks: R.0(b), A.1, A.2, S.8, R.0(d)
sec = "S8_lattice"


def build_lattice(sides, seam, field, L=3):
    sides = tuple(sides)
    sites = list(itertools.product(*[range(s) for s in sides]))
    index = {x: i for i, x in enumerate(sites)}
    V = len(sites)
    Wl = {}
    for x in sites:
        for mu in range(4):
            if field == "haar":
                u = su2()
            elif field == "near":
                xi = rng.normal(size=3)
                h = 0.1 * (xi[0] * s1 + xi[1] * s2 + xi[2] * s3)
                w_, vv = np.linalg.eigh(h)
                u = vv @ np.diag(np.exp(1j * w_)) @ vv.conj().T
            else:
                u = s0
            sgn = -1.0 if (mu == 0 and seam is not None and x[0] == seam) else 1.0
            Wl[(x, mu)] = sgn * Ad(u)

    def shift(x, mu, d=1):
        y = list(x)
        y[mu] = (y[mu] + d) % sides[mu]
        return tuple(y)

    T = []
    for mu in range(4):
        Tm = np.zeros((3 * V, 3 * V))
        for x in sites:
            i, j = index[x], index[shift(x, mu)]
            Tm[3 * i:3 * i + 3, 3 * j:3 * j + 3] += Wl[(x, mu)]
        T.append(Tm)
    # coarse lattice and Q (path average from centre LX to x)
    csides = tuple(s // L for s in sides)
    csites = list(itertools.product(*[range(s) for s in csides]))
    cindex = {X: i for i, X in enumerate(csites)}
    Qm = np.zeros((3 * len(csites), 3 * V))
    h = (L - 1) // 2
    for X in csites:
        c = tuple((L * X[mu]) % sides[mu] for mu in range(4))
        for r in itertools.product(range(-h, h + 1), repeat=4):
            x = tuple((c[mu] + r[mu]) % sides[mu] for mu in range(4))
            steps = []
            for mu in range(4):
                steps += [(mu, int(np.sign(r[mu])))] * abs(r[mu])
            orders = set(itertools.permutations(steps))
            Pi = np.zeros((3, 3))
            for od in orders:
                z = c
                Wp = np.eye(3)
                for (mu, sg) in od:
                    if sg > 0:
                        Wp = Wp @ Wl[(z, mu)]
                        z = shift(z, mu, 1)
                    else:
                        zprev = shift(z, mu, -1)
                        Wp = Wp @ Wl[(zprev, mu)].T
                        z = zprev
                assert z == x
                Pi += Wp
            Pi /= len(orders)
            I_, j_ = cindex[X], index[x]
            Qm[3 * I_:3 * I_ + 3, 3 * j_:3 * j_ + 3] += Pi / L ** 2
    return T, Qm, V, len(csites)


def DW_full(T, m, V):
    D = (m + 4) * np.eye(12 * V, dtype=complex)
    for mu in range(4):
        D -= 0.5 * (np.kron(T[mu], I4 - G[mu]) + np.kron(T[mu].T, I4 + G[mu]))
    return D


rows8 = []
BL = 27.0 * 8 / 8  # L^3 (L^2-1)/8 at L=3
for sides, seam, field in (((3, 3, 3, 3), 1, "haar"), ((3, 3, 3, 3), 1, "near"), ((3, 3, 3, 3), None, "one"), ((6, 3, 3, 3), 5, "haar")):
    T, Qm, V, Vc = build_lattice(sides, seam, field)
    lap = sum((Tm - np.eye(3 * V)).T @ (Tm - np.eye(3 * V)) for Tm in T)
    assert np.all(np.isfinite(lap)) and np.all(np.isfinite(Qm))
    a2 = np.linalg.eigvalsh(Qm.T @ Qm + BL * lap)[0]
    qn = np.linalg.norm(Qm, 2)
    row = {"sides": sides, "seam": seam, "field": field, "lambda_min(Q^TQ + B_3 sum (T-1)^T(T-1)) (A.2 needs >= 1)": a2,
           "||Q||": qn, "Q Q^T - 1 (U=1 only)": mx(Qm @ Qm.T - np.eye(3 * Vc)) if field == "one" else None}
    okrow = a2 >= 1 - 1e-10 and qn <= 1 + 1e-12
    if sides == (3, 3, 3, 3):
        Cn = np.kron(np.eye(3 * V), C4)
        Bn = np.kron(np.eye(3 * V), B4)
        G5n = np.kron(np.eye(3 * V), G5)
        Qf = np.kron(Qm, I4)
        for m, a in ((0.05, 1.0), (-0.005, 0.01), (-0.01, 1.0), (0.2, 1.0)):
            D = DW_full(T, m, V)
            M = D + a * Qf.T @ Qf
            assert np.all(np.isfinite(M))
            ReD_formula = np.kron(m * np.eye(3 * V) + 0.5 * lap, I4)
            lm = np.linalg.eigvalsh(herm(M))[0]
            row[f"m={m},a={a}"] = {"CD antisym": mx(Cn @ D + (Cn @ D).T), "conj D - BDB^-1": mx(D.conj() - Bn @ D @ Bn.T),
                                   "D^+ - g5 D g5": mx(D.conj().T - G5n @ D @ G5n), "Re D_W - A.1 formula": mx(herm(D) - ReD_formula),
                                   "lambda_min Re M": lm, "m + min(a,1/54)": m + min(a, 1 / 54),
                                   "||M^-1|| * (m+gamma)": np.linalg.norm(np.linalg.inv(M), 2) * (m + min(a, 1 / 54))}
            okrow = okrow and lm >= m + min(a, 1 / 54) - 1e-10 and mx(Cn @ D + (Cn @ D).T) < 1e-12 and mx(D.conj() - Bn @ D @ Bn.T) < 1e-12 \
                and mx(herm(D) - ReD_formula) < 1e-12
    rows8.append(row)
    rec(sec, f"{sides} seam={seam} {field}", row, okrow)

OUT["checks"] = NCHECK[0]
OUT["failed"] = FAILS
OUT["runtime_s"] = round(time.time() - T0, 1)


def conv(o):
    if isinstance(o, dict):
        return {str(k): conv(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [conv(v) for v in o]
    if isinstance(o, (np.floating,)):
        return float(o)
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, (np.bool_,)):
        return bool(o)
    if isinstance(o, complex):
        return [o.real, o.imag]
    return o


Path(__file__).with_name("review_checks.json").write_text(json.dumps(conv(OUT), indent=1))
print(f"{NCHECK[0] - len(FAILS)}/{NCHECK[0]} checks passed, {OUT['runtime_s']} s")
for f in FAILS:
    print("FAIL", f)
