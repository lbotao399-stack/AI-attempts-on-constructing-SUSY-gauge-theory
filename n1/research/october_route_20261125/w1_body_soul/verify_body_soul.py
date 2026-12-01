"""Finite replay for W1 (Issue #115, route W-Oct): reality, Gram bound, exact step, sub-step composition.

Run:  python3 -I -B verify_body_soul.py        (numpy only, fixed seeds)
Writes body_soul_verification.json next to this file.  Finite checks of statements of README.md, not proofs.

Grassmann algebra on n <= 16 generators: dense complex arrays indexed by bitmasks I,
psi_I = psi_{i_1} psi_{i_2} ... psi_{i_k} with i_1 < i_2 < ... (bit positions ascending).
Berezin integral over a set S of generators = coefficient (written on the left) of the ordered top monomial of S.
Spin conventions of note 15 (N15): gamma_0 = sigma_3 x 1, gamma_i = -sigma_2 x sigma_i, C = sigma_1 x eps, B = C gamma_5.
Index order of fermion vectors: ((site, colour), spin).

Sections
  R1  spin algebra (exact).
  R2  the antilinear map J: automorphism, J^2 = parity, Berezin compatibility (full and partial),
      the order-reversing variant is an anti-automorphism that flips the sign of bilinears.
  R3  J-invariance of psi^T C D_W psi and psi^T C Q^T Q psi: one-site torus, adjoint SU(2) links, 12 generators.
  R4  reality of <e^{-W}>_M for J-invariant quartic W (control: non-invariant W).
  S1  Pfaffian Wick formula for all 4096 monomials, Gram bound, expectation bound (12 generators).
  S2  4D lattices with the centred path-average Q of N15: gap (Q4), Gram bound, Pfaffian positivity,
      accretive Schur complement inequality, m > 0 propagation bound.
  S3  counterexample to the rooted-norm version of the expectation bound.
  P1  exact step on a toy fine/coarse pair (colour reduced to 1; 12 fine + 4 coarse generators).
  C1  composition of two sub-steps: convolution formula of the composed kernel (16 generators),
      sequential = one-shot, body positivity after each sub-step.
"""

import json
import math
import platform
import time
from pathlib import Path

import numpy as np

T_START = time.time()
SEED = 20261125
np.seterr(divide="ignore", over="ignore", invalid="ignore")
RNG = np.random.default_rng(SEED)
OUT = {"seed": SEED, "numpy": np.__version__, "python": platform.python_version()}
ASSERTIONS = []


def check(name, cond, value):
    ASSERTIONS.append({"name": name, "passed": bool(cond), "value": value})
    assert cond, f"assertion failed: {name}: {value}"


def mx(a):
    a = np.asarray(a)
    assert np.all(np.isfinite(a))
    return float(np.max(np.abs(a))) if a.size else 0.0


# ============================================================================ spin matrices (N15 conventions)
PAULI = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
Z2 = np.zeros((2, 2), complex)
I2 = np.eye(2, dtype=complex)
I4 = np.eye(4, dtype=complex)
GAMMA = [np.kron(PAULI[2], I2)] + [-np.kron(PAULI[1], s) for s in PAULI]
EPS = 1j * PAULI[1]                                   # [[0, 1], [-1, 0]]
C4 = np.kron(PAULI[0], EPS)
G5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]
B4 = C4 @ G5


def pf_dense(a):
    """Pfaffian of a complex antisymmetric matrix (pivoted Parlett-Reid). Returns (phase, log|Pf|)."""
    a = np.array(a, dtype=complex)
    n = a.shape[0]
    assert n % 2 == 0
    phase, logabs = 1.0 + 0j, 0.0
    for k in range(0, n - 1, 2):
        kp = k + 1 + int(np.argmax(np.abs(a[k, k + 1:])))
        if kp != k + 1:
            a[[k + 1, kp], :] = a[[kp, k + 1], :]
            a[:, [k + 1, kp]] = a[:, [kp, k + 1]]
            phase = -phase
        piv = a[k, k + 1]
        if piv == 0:
            return 0.0 + 0j, -math.inf
        phase *= piv / abs(piv)
        logabs += math.log(abs(piv))
        if k + 2 < n:
            ra = a[k, k + 2:].copy()
            rb = a[k + 1, k + 2:].copy()
            a[k + 2:, k + 2:] += (np.outer(rb, ra) - np.outer(ra, rb)) / piv
    return phase, logabs


def pf(a):
    if a.shape[0] == 0:
        return 1.0 + 0j
    ph, la = pf_dense(a)
    return ph * math.exp(la) if la > -math.inf else 0j


def section_r1():
    out = {}
    exact = lambda x, y: bool(np.array_equal(x, y))
    ci = -C4
    out["C_real_antisymmetric"] = exact(C4.imag, np.zeros((4, 4))) and exact(C4.T, -C4)
    out["C^2=-1"] = exact(C4 @ C4, -I4)
    out["C_gamma_C^-1=-gamma^T"] = [exact(C4 @ g @ ci, -g.T) for g in GAMMA]
    out["gamma5=-sigma1x1"] = exact(G5, -np.kron(PAULI[0], I2))
    out["C_gamma5=gamma5_C"] = exact(C4 @ G5, G5 @ C4)
    out["B=-1xeps"] = exact(B4, -np.kron(I2, EPS))
    out["B_real_orthogonal"] = exact(B4.imag, np.zeros((4, 4))) and exact(B4.T @ B4, I4)
    out["B^2=-1"] = exact(B4 @ B4, -I4)
    out["B_gamma_B^-1=conj_gamma"] = [exact(B4 @ g @ B4.T, g.conj()) for g in GAMMA]
    out["B^T_C_B=C"] = exact(B4.T @ C4 @ B4, C4)
    out["det_B"] = float(np.linalg.det(B4).real)
    out["Pf_C4"] = pf(C4).real
    out["Pf(1_3 x C)"] = pf(np.kron(np.eye(3), C4)).real
    # commutant of {gamma_mu} is the scalars: dimension of {X : X gamma_mu = gamma_mu X} equals 1
    rows = np.vstack([np.kron(I4, g.T) - np.kron(g, I4) for g in GAMMA])
    sv = np.linalg.svd(rows, compute_uv=False)
    out["commutant_dimension"] = int(np.sum(sv < 1e-12))
    for k, v in out.items():
        if isinstance(v, list):
            check(f"R1 {k}", all(v), v)
        elif isinstance(v, bool):
            check(f"R1 {k}", v, v)
    check("R1 det B = 1", abs(out["det_B"] - 1) < 1e-14, out["det_B"])
    check("R1 Pf(C) = -1", abs(out["Pf_C4"] + 1) < 1e-14, out["Pf_C4"])
    check("R1 Pf(1_3 x C) = -1", abs(out["Pf(1_3 x C)"] + 1) < 1e-14, out["Pf(1_3 x C)"])
    check("R1 commutant of gammas is 1-dimensional", out["commutant_dimension"] == 1, out["commutant_dimension"])
    return out


# ============================================================================ Grassmann algebra
def popcount(a):
    a = np.array(a, dtype=np.int64)
    c = np.zeros_like(a)
    while np.any(a):
        c += a & 1
        a = a >> 1
    return c


class Grass:
    """Grassmann algebra over C with generators 0..n-1."""

    def __init__(self, n):
        self.n, self.N = n, 1 << n
        self.idx = np.arange(self.N, dtype=np.int64)
        self.deg = popcount(self.idx)
        self.below = [popcount(self.idx & ((1 << i) - 1)) & 1 for i in range(n)]
        self._ls = {}

    def zero(self):
        return np.zeros(self.N, complex)

    def one(self):
        z = self.zero()
        z[0] = 1.0
        return z

    def left_sign(self, I):
        """s(J) with psi_I psi_J = s(J) psi_{I|J} for J disjoint from I."""
        if I in self._ls:
            return self._ls[I]
        s = np.zeros(self.N, np.int64)
        for i in range(self.n):
            if I >> i & 1:
                s ^= self.below[i]
        out = 1 - 2 * s
        if self.n <= 12:
            self._ls[I] = out
        return out

    def compile(self, terms):
        """left multiplication by sum_I c_I psi_I (terms: dict mask -> coefficient)."""
        dst, src, val = [], [], []
        for I, c in terms.items():
            if c == 0:
                continue
            ok = (self.idx & I) == 0
            J = self.idx[ok]
            dst.append(J | I)
            src.append(J)
            val.append(c * self.left_sign(I)[ok])
        if not dst:
            return np.zeros(0, np.int64), np.zeros(0, np.int64), np.zeros(0, complex)
        return np.concatenate(dst), np.concatenate(src), np.concatenate(val)

    def apply(self, op, F):
        dst, src, val = op
        w = val * F[src]
        return (np.bincount(dst, weights=w.real, minlength=self.N)
                + 1j * np.bincount(dst, weights=w.imag, minlength=self.N))

    def mul(self, F, G):
        terms = {int(I): F[I] for I in np.nonzero(F)[0]}
        return self.apply(self.compile(terms), G)

    def exp_even(self, terms):
        """exp of an even element with zero body (sum_k X^k / k!, X^{n/2+1} = 0)."""
        for I in terms:
            assert I != 0 and bin(I).count("1") % 2 == 0
        op = self.compile(terms)
        out, t = self.one(), self.one()
        for k in range(1, self.n // 2 + 1):
            t = self.apply(op, t) / k
            out = out + t
        return out

    def expneg(self, terms):
        """exp(-X) for X = sum_I c_I psi_I even with zero body."""
        return self.exp_even({I: -c for I, c in terms.items()})

    def log_body1(self, E):
        """log of an even element with body 1 (finite series)."""
        assert abs(E[0] - 1) < 1e-12
        X = E.copy()
        X[0] = 0.0
        out, p = self.zero(), self.one()
        for k in range(1, self.n // 2 + 1):
            p = self.mul(X, p)
            out = out + ((-1) ** (k + 1)) / k * p
        return out

    def exp_dense(self, X):
        assert abs(X[0]) == 0
        out, p = self.one(), self.one()
        for k in range(1, self.n // 2 + 1):
            p = self.mul(X, p) / k
            out = out + p
        return out

    def berezin(self, F, S):
        """integral over the generators in mask S (left coefficient of the ordered top monomial of S);
        the result lives in the algebra of the remaining generators, relabelled 0,1,... in increasing order."""
        A = self.idx[(self.idx & S) == 0]
        cnt = np.zeros(A.shape, np.int64)
        for a in range(self.n):
            if S >> a & 1:
                continue
            cnt += ((A >> a) & 1) * bin(S & ((1 << a) - 1)).count("1")
        eps = 1 - 2 * (cnt & 1)                         # psi_A psi_S = eps psi_{A|S}
        kept = [a for a in range(self.n) if not (S >> a & 1)]
        new = np.zeros(A.shape, np.int64)
        for p, a in enumerate(kept):
            new |= ((A >> a) & 1) << p
        out = np.zeros(1 << len(kept), complex)
        out[new] = eps * F[A | S]
        return out

    def parity(self, F):
        return (1 - 2 * (self.deg & 1)) * F

    def gnorm(self, F, h):
        """|F|_h = sum_I h^{|I|} |F_I|."""
        return float(np.sum(np.abs(F) * float(h) ** self.deg))


def embed(F, pos, nbig):
    """element of the algebra on len(pos) generators -> algebra on nbig generators, generator p -> pos[p] (increasing)."""
    assert all(pos[i] < pos[i + 1] for i in range(len(pos) - 1))
    idx = np.arange(len(F), dtype=np.int64)
    new = np.zeros_like(idx)
    for p, b in enumerate(pos):
        new |= ((idx >> p) & 1) << b
    out = np.zeros(1 << nbig, complex)
    out[new] = F
    return out


def embed_terms(terms, pos):
    out = {}
    for I, c in terms.items():
        m = 0
        for p, b in enumerate(pos):
            if I >> p & 1:
                m |= 1 << b
        out[m] = out.get(m, 0) + c
    return out


def add_terms(*ds, scales=None):
    out = {}
    scales = scales or [1.0] * len(ds)
    for d, s in zip(ds, scales):
        for I, c in d.items():
            out[I] = out.get(I, 0) + s * c
    return {I: c for I, c in out.items() if c != 0}


def quad_terms(A, pos=None):
    """Omega_A = (1/2) psi^T A psi = sum_{i<j} A_ij psi_i psi_j  (A antisymmetric)."""
    n = A.shape[0]
    pos = list(range(n)) if pos is None else pos
    assert mx(A + A.T) < 1e-12 * max(1.0, mx(A))
    t = {}
    for i in range(n):
        for j in range(i + 1, n):
            if A[i, j] != 0:
                t[(1 << pos[i]) | (1 << pos[j])] = complex(A[i, j])
    return t


def terms_to_dense(g, terms):
    F = g.zero()
    for I, c in terms.items():
        F[I] += c
    return F


def quad_part(F, n):
    """antisymmetric A with Omega_A = degree-2 part of F."""
    A = np.zeros((n, n), complex)
    for i in range(n):
        for j in range(i + 1, n):
            A[i, j] = F[(1 << i) | (1 << j)]
            A[j, i] = -A[i, j]
    return A


class JMap:
    """J(c psi_{i1}...psi_{ik}) = conj(c) (B psi)_{i1}...(B psi)_{ik} for a signed permutation matrix B."""

    def __init__(self, g, Bn, reverse=False):
        n = g.n
        pi = np.zeros(n, int)
        s = np.zeros(n, int)
        for i in range(n):
            nz = np.nonzero(np.abs(Bn[i]) > 0)[0]
            assert len(nz) == 1 and abs(abs(Bn[i, nz[0]]) - 1) == 0 and Bn[i, nz[0]].imag == 0
            pi[i], s[i] = nz[0], int(Bn[i, nz[0]].real)
        idx = g.idx
        tgt = np.zeros_like(idx)
        neg = np.zeros_like(idx)
        inv = np.zeros_like(idx)
        for i in range(n):
            bit = (idx >> i) & 1
            tgt |= bit << pi[i]
            if s[i] < 0:
                neg += bit
            for k in range(i + 1, n):
                if pi[i] > pi[k]:
                    inv += bit & ((idx >> k) & 1)
        sign = 1 - 2 * ((neg + inv) & 1)
        if reverse:                       # (B psi)_{ik} ... (B psi)_{i1}: extra (-1)^{k(k-1)/2}
            d = g.deg
            sign = sign * (1 - 2 * ((d * (d - 1) // 2) & 1))
        self.tgt, self.sign, self.pi, self.s = tgt, sign, pi, s

    def __call__(self, F):
        out = np.zeros_like(F)
        out[self.tgt] = self.sign * np.conj(F)
        return out

    def terms(self, t):
        out = {}
        for I, c in t.items():
            out[int(self.tgt[I])] = out.get(int(self.tgt[I]), 0) + int(self.sign[I]) * np.conj(c)
        return out


def bfull(nsite_colour):
    return np.kron(np.eye(nsite_colour), B4).real


def cfull(nsite_colour):
    return np.kron(np.eye(nsite_colour), C4).real


# ============================================================================ gauge fields and operators (N15 constructions)
def haar_su2(rng, size):
    q = rng.normal(size=(size, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    return q[:, 0, None, None] * np.eye(2) + 1j * sum(q[:, a + 1, None, None] * PAULI[a] for a in range(3))


def near_identity_su2(rng, size, eps):
    th = eps * rng.normal(size=(size, 3))
    ang = np.linalg.norm(th, axis=1)
    unit = th / ang[:, None]
    return (np.cos(ang / 2)[:, None, None] * np.eye(2)
            + 1j * np.sin(ang / 2)[:, None, None] * sum(unit[:, a, None, None] * PAULI[a] for a in range(3)))


def adjoint(u):
    out = np.zeros(u.shape[:-2] + (3, 3))
    ud = np.conj(np.swapaxes(u, -1, -2))
    for a in range(3):
        for b in range(3):
            out[..., a, b] = 0.5 * np.einsum("...ii->...", PAULI[a] @ u @ PAULI[b] @ ud).real
    return out


def dirac(t, m):
    """D_W(m) = m + 4 - 1/2 sum_mu [(1 - gamma_mu) T_mu + (1 + gamma_mu) T_mu^T] on ((site, colour), spin)."""
    n = t.shape[1]
    d = (m + 4.0) * np.eye(4 * n, dtype=complex)
    for mu in range(4):
        d -= 0.5 * (np.kron(t[mu], I4 - GAMMA[mu]) + np.kron(t[mu].T, I4 + GAMMA[mu]))
    return d


def lift(a):
    return np.kron(a, I4)


class Lattice:
    def __init__(self, shape, block, seam):
        import itertools
        self.N = np.array(shape, dtype=int)
        self.L = block
        self.h = (block - 1) // 2
        assert block % 2 == 1 and all(s % block == 0 for s in shape)
        self.n = self.N // block
        self.V = int(np.prod(self.N))
        self.Vc = int(np.prod(self.n))
        self.sites = np.array(list(itertools.product(*[range(s) for s in self.N])), dtype=int)
        self.csites = np.array(list(itertools.product(*[range(s) for s in self.n])), dtype=int)
        self.seam = seam
        self.unit = np.eye(4, dtype=int)

    def idx(self, x):
        x = np.mod(np.asarray(x), self.N)
        return ((x[..., 0] * self.N[1] + x[..., 1]) * self.N[2] + x[..., 2]) * self.N[3] + x[..., 3]

    def seam_signs(self):
        s = np.ones((self.V, 4))
        if self.seam is not None:
            axis, tau = self.seam
            s[self.sites[:, axis] == tau % self.N[axis], axis] = -1.0
        return s


def shifts(lat, w):
    t = np.zeros((4, 3 * lat.V, 3 * lat.V))
    for mu in range(4):
        fwd = lat.idx(lat.sites + lat.unit[mu])
        for i in range(lat.V):
            j = fwd[i]
            t[mu, 3 * i:3 * i + 3, 3 * j:3 * j + 3] = w[i, mu]
    return t


def block_average(lat, w):
    """Q of N15 Sec. 1.4 on site x colour: (Q psi)(X) = L^-2 sum_{x in B(X)} Pi(X <- x) psi(x), Pi = path average."""
    import itertools
    q = np.zeros((3 * lat.Vc, 3 * lat.V))
    offs = [np.array(r) for r in itertools.product(range(-lat.h, lat.h + 1), repeat=4)]
    offs.sort(key=lambda r: int(np.abs(r).sum()))
    for xi, xc in enumerate(lat.csites):
        c = lat.L * xc
        pi = {}
        for r in offs:
            length = int(np.abs(r).sum())
            x = c + r
            if length == 0:
                pi[tuple(r)] = np.eye(3)
            else:
                acc = np.zeros((3, 3))
                for mu in range(4):
                    if r[mu] == 0:
                        continue
                    sg = 1 if r[mu] > 0 else -1
                    rp = r - sg * lat.unit[mu]
                    link = w[lat.idx(c + rp), mu] if sg > 0 else w[lat.idx(x), mu].T
                    acc += (abs(int(r[mu])) / length) * (pi[tuple(rp)] @ link)
                pi[tuple(r)] = acc
            j = int(lat.idx(x))
            q[3 * xi:3 * xi + 3, 3 * j:3 * j + 3] += pi[tuple(r)] / lat.L ** 2
    return q


# ============================================================================ R2: the map J
def random_element(g, rng, parity=None):
    F = rng.normal(size=g.N) + 1j * rng.normal(size=g.N)
    if parity == "even":
        F[g.deg % 2 == 1] = 0
    elif parity == "odd":
        F[g.deg % 2 == 0] = 0
    return F


def section_r2():
    out = {}
    g = Grass(12)
    Bn = bfull(3)
    J = JMap(g, Bn)
    Jrev = JMap(g, Bn, reverse=True)
    res_aut, res_antiaut, res_rev_aut = 0.0, 0.0, 0.0
    for trial in range(3):
        F, G = random_element(g, RNG), random_element(g, RNG)
        lhs = J(g.mul(F, G))
        res_aut = max(res_aut, mx(lhs - g.mul(J(F), J(G))) / mx(lhs))
        lr = Jrev(g.mul(F, G))
        res_antiaut = max(res_antiaut, mx(lr - g.mul(Jrev(G), Jrev(F))) / mx(lr))
        res_rev_aut = max(res_rev_aut, mx(lr - g.mul(Jrev(F), Jrev(G))) / mx(lr))
    out["J(FG)-J(F)J(G), relative"] = res_aut
    out["reversed variant: Jr(FG)-Jr(G)Jr(F), relative"] = res_antiaut
    out["reversed variant: Jr(FG)-Jr(F)Jr(G), relative (not an automorphism)"] = res_rev_aut
    X = RNG.normal(size=(12, 12)) + 1j * RNG.normal(size=(12, 12))
    A = X - X.T
    OmA = terms_to_dense(g, quad_terms(A))
    out["J(Omega_A) - Omega_{B^T conj(A) B}, random A"] = mx(J(OmA) - terms_to_dense(g, quad_terms(Bn.T @ A.conj() @ Bn)))
    check("R2 J(Omega_A) = Omega_{B^T conj(A) B}", out["J(Omega_A) - Omega_{B^T conj(A) B}, random A"] < 1e-14,
          out["J(Omega_A) - Omega_{B^T conj(A) B}, random A"])
    F = random_element(g, RNG)
    c = 0.3 - 1.7j
    out["J(cF)-conj(c)J(F)"] = mx(J(c * F) - np.conj(c) * J(F))
    out["J(J(F))-parity(F)"] = mx(J(J(F)) - g.parity(F))
    out["J(J(F))-F (odd part present)"] = mx(J(J(F)) - F)
    top = g.N - 1
    out["int J(F) - det(B) conj(int F)"] = abs(J(F)[top] - np.linalg.det(Bn) * np.conj(F[top]))
    out["det B_f (12 generators)"] = float(np.linalg.det(Bn))
    # partial integration in a joint algebra chi (4) + psi (8): int dpsi J(F) = J_c(int dpsi F)
    gj = Grass(12)
    Jj = JMap(gj, np.kron(np.eye(3), B4).real)
    Jc = JMap(Grass(4), B4.real)
    F = random_element(gj, RNG)
    Spsi = sum(1 << b for b in range(4, 12))
    out["int dpsi J(F) - J_c(int dpsi F)"] = mx(gj.berezin(Jj(F), Spsi) - Jc(gj.berezin(F, Spsi)))
    check("R2 J automorphism", res_aut < 1e-13, res_aut)
    check("R2 reversed variant is an anti-automorphism", res_antiaut < 1e-13, res_antiaut)
    check("R2 reversed variant is not an automorphism", res_rev_aut > 1e-2, res_rev_aut)
    check("R2 J antilinear", out["J(cF)-conj(c)J(F)"] < 1e-13, out["J(cF)-conj(c)J(F)"])
    check("R2 J^2 = parity", out["J(J(F))-parity(F)"] == 0, out["J(J(F))-parity(F)"])
    check("R2 J^2 != id on odd part", out["J(J(F))-F (odd part present)"] > 1, out["J(J(F))-F (odd part present)"])
    check("R2 Berezin compatibility", out["int J(F) - det(B) conj(int F)"] < 1e-13, out["int J(F) - det(B) conj(int F)"])
    check("R2 partial Berezin compatibility", out["int dpsi J(F) - J_c(int dpsi F)"] < 1e-13,
          out["int dpsi J(F) - J_c(int dpsi F)"])
    return out, g, J, Jrev


# ============================================================================ R3, R4, S1 on one site (12 generators)
def one_site_links(rng):
    """one-site 4D torus: all links are self-loops; antiperiodic time (seam sign -1 on the mu = 0 link)."""
    u = haar_su2(rng, 4)
    w = adjoint(u)
    w[0] *= -1.0
    return w                                              # shape (4, 3, 3), O(3)


def random_quartic(g, rng, nterms, groups=None):
    """random sparse quartic with complex coefficients; monomials inside one of the generator groups."""
    terms = {}
    groups = groups or [list(range(g.n))]
    while len(terms) < nterms:
        grp = groups[rng.integers(len(groups))]
        if len(grp) < 4:
            continue
        sel = rng.choice(grp, size=4, replace=False)
        m = int(sum(1 << int(b) for b in sel))
        terms[m] = complex(rng.normal() + 1j * rng.normal())
    return terms


def j_symmetrize(J, terms):
    return add_terms(terms, J.terms(terms), scales=[0.5, 0.5])


def section_r3_r4_s1(g, J, Jrev):
    out = {}
    w = one_site_links(RNG)
    t = np.stack([w[mu] for mu in range(4)])
    m, a = 0.1, 1.0
    D = dirac(t, m)
    Cf, Bf = cfull(3), bfull(3)
    q = RNG.normal(size=(3, 3)) / 2
    QtQ = lift(q.T @ q)
    M = D + a * QtQ
    g5f = lift(np.eye(3)) @ np.kron(np.eye(3), G5)
    out["one-site links orthogonal"] = mx(np.einsum("mab,mcb->mac", w, w) - np.eye(3))
    out["C_f D_W antisymmetric"] = mx(Cf @ D + (Cf @ D).T)
    out["conj(D_W) - B D_W B^-1"] = mx(D.conj() - Bf @ D @ Bf.T)
    out["D_W^dagger - gamma5 D_W gamma5"] = mx(D.conj().T - g5f @ D @ g5f)
    out["C_f Q^TQ antisymmetric"] = mx(Cf @ QtQ + (Cf @ QtQ).T)
    OmD = terms_to_dense(g, quad_terms(Cf @ D))
    OmQ = terms_to_dense(g, quad_terms(Cf @ QtQ))
    out["J(Omega_{C D_W}) - Omega_{C D_W}"] = mx(J(OmD) - OmD)
    out["J(Omega_{C Q^TQ}) - Omega_{C Q^TQ}"] = mx(J(OmQ) - OmQ)
    out["reversed variant: Jr(Omega) + Omega"] = mx(Jrev(OmD) + OmD)
    Dc = dirac(t, 0.1 + 0.05j)
    OmDc = terms_to_dense(g, quad_terms(Cf @ Dc))
    out["control: complex mass, J(Omega) - Omega"] = mx(J(OmDc) - OmDc)
    check("R3 C D_W antisymmetric", out["C_f D_W antisymmetric"] < 1e-14, out["C_f D_W antisymmetric"])
    check("R3 B-reality of D_W", out["conj(D_W) - B D_W B^-1"] < 1e-14, out["conj(D_W) - B D_W B^-1"])
    check("R3 gamma5-hermiticity of D_W", out["D_W^dagger - gamma5 D_W gamma5"] < 1e-14,
          out["D_W^dagger - gamma5 D_W gamma5"])
    check("R3 J-invariance of psi^T C D_W psi", out["J(Omega_{C D_W}) - Omega_{C D_W}"] < 1e-14,
          out["J(Omega_{C D_W}) - Omega_{C D_W}"])
    check("R3 J-invariance of psi^T C Q^TQ psi", out["J(Omega_{C Q^TQ}) - Omega_{C Q^TQ}"] < 1e-14,
          out["J(Omega_{C Q^TQ}) - Omega_{C Q^TQ}"])
    check("R3 reversed variant flips the bilinear", out["reversed variant: Jr(Omega) + Omega"] < 1e-14,
          out["reversed variant: Jr(Omega) + Omega"])
    check("R3 control (complex mass) breaks invariance", out["control: complex mass, J(Omega) - Omega"] > 1e-2,
          out["control: complex mass, J(Omega) - Omega"])

    # ---- R4 reality of <e^{-W}>_M
    A = Cf @ M
    qM = quad_terms(A)
    E0 = g.expneg(qM)
    Z0 = E0[g.N - 1]
    pfA = pf(A)
    out["int e^{-Omega_{CM}} - Pf(CM), relative"] = abs(Z0 - pfA) / abs(pfA)
    out["Pf(CM)/Pf(C) phase"] = [float((pfA / pf(Cf)).real), float((pfA / pf(Cf)).imag)]
    out["lambda_min Re M (one site)"] = float(np.linalg.eigvalsh((M + M.conj().T) / 2)[0])
    Minv = np.linalg.inv(M)
    Gam = math.sqrt(np.linalg.norm(Minv, 2))
    out["Gamma = ||M^-1||^{1/2}"] = Gam
    reality = []
    for trial in range(4):
        W0 = random_quartic(g, RNG, 40)
        Wj = j_symmetrize(J, W0)
        Wd = terms_to_dense(g, Wj)
        check("R4 W is J-invariant", mx(J(Wd) - Wd) < 1e-14, mx(J(Wd) - Wd))
        target = [0.2, 0.5, 1.0, 3.0][trial]
        s = target / g.gnorm(Wd, Gam)
        Wj = {I: s * c for I, c in Wj.items()}
        W0s = {I: s * c for I, c in W0.items()}
        ZW = g.expneg(add_terms(qM, Wj))[g.N - 1]
        ZW0 = g.expneg(add_terms(qM, W0s))[g.N - 1]
        ev, ev0 = ZW / Z0, ZW0 / Z0
        reality.append({"|W|_Gamma": target, "<e^-W>": [ev.real, ev.imag], "|Im|/|.|": abs(ev.imag) / abs(ev),
                        "control non-invariant W0: |Im|/|.|": abs(ev0.imag) / abs(ev0),
                        "|<e^-W>-1|": abs(ev - 1), "bound e^{|W|}-1": math.exp(target) - 1})
        check("R4 <e^-W> real", abs(ev.imag) / abs(ev) < 1e-12, abs(ev.imag) / abs(ev))
        check("R4 control is not real", abs(ev0.imag) / abs(ev0) > 1e-9, abs(ev0.imag) / abs(ev0))
        check("S1 expectation bound", abs(ev - 1) <= math.exp(target) - 1 + 1e-12, [abs(ev - 1), math.exp(target) - 1])
        if target < math.log(2):
            check("S1 positivity under |W|_Gamma < log 2", ev.real > 0, ev.real)
    out["R4/S1 random J-invariant quartics"] = reality
    check("R4 Pf normalization", out["int e^{-Omega_{CM}} - Pf(CM), relative"] < 1e-12,
          out["int e^{-Omega_{CM}} - Pf(CM), relative"])
    check("R4 Pf(CM)/Pf(C) > 0", out["Pf(CM)/Pf(C) phase"][0] > 0 and abs(out["Pf(CM)/Pf(C) phase"][1]) < 1e-10,
          out["Pf(CM)/Pf(C) phase"])

    # ---- S1 Wick formula and Gram bound, all monomials
    def wick_gram(A, Mop, label):
        E = g.expneg(quad_terms(A))
        Z = E[g.N - 1]
        S = np.linalg.inv(A)
        Minv = np.linalg.inv(Mop)
        G2 = np.linalg.norm(Minv, 2)
        colnorm = np.linalg.norm(Minv @ np.linalg.inv(cfull(3)), axis=0)
        full = g.N - 1
        worst_wick, worst_gram, worst_col, odd_max = 0.0, 0.0, 0.0, 0.0
        for I in range(g.N):
            comp = full ^ I
            val = g.left_sign(I)[comp] * E[comp] / Z            # <psi_I> = eps(I, I^c) E_{I^c} / Z
            k = bin(I).count("1")
            if k % 2:
                odd_max = max(odd_max, abs(val))
                continue
            sel = [b for b in range(g.n) if I >> b & 1]
            p = pf(S[np.ix_(sel, sel)])
            worst_wick = max(worst_wick, abs(val - p))
            if k == 0:
                continue
            worst_gram = max(worst_gram, abs(val) / G2 ** (k / 2))
            worst_col = max(worst_col, abs(val) / float(np.prod(np.sqrt(colnorm[sel]))))
        return {"case": label, "Gamma^2 = ||M^-1||": float(G2), "max |<psi_I> - Pf(S_II)|": worst_wick,
                "max_{|I|>=2} |<psi_I>| / Gamma^|I|": worst_gram,
                "max_{|I|>=2} |<psi_I>| / prod_i ||M^-1 C^-1 e_i||^(1/2)": worst_col,
                "max |<psi_I>|, |I| odd": odd_max}

    rows = [wick_gram(A, M, "D_W(0.1) + Q^TQ, one site, adjoint Haar links")]
    X = RNG.normal(size=(12, 12)) + 1j * RNG.normal(size=(12, 12))
    Mgen = 1.5 * np.eye(12) + 0.4 * X                       # no reality, no antisymmetry structure assumed
    Ag = Cf @ Mgen
    Ag = (Ag - Ag.T) / 2
    Mgen = np.linalg.inv(Cf) @ Ag
    rows.append(wick_gram(Ag, Mgen, "random complex C M (no reality)"))
    out["S1 Wick and Gram, all 4096 monomials"] = rows
    for r in rows:
        check("S1 Wick formula", r["max |<psi_I> - Pf(S_II)|"] < 1e-11, r["max |<psi_I> - Pf(S_II)|"])
        check("S1 Gram bound", r["max_{|I|>=2} |<psi_I>| / Gamma^|I|"] <= 1 + 1e-12, r["max_{|I|>=2} |<psi_I>| / Gamma^|I|"])
        check("S1 column Gram bound", r["max_{|I|>=2} |<psi_I>| / prod_i ||M^-1 C^-1 e_i||^(1/2)"] <= 1 + 1e-12,
              r["max_{|I|>=2} |<psi_I>| / prod_i ||M^-1 C^-1 e_i||^(1/2)"])
        check("S1 odd moments vanish", r["max |<psi_I>|, |I| odd"] == 0, r["max |<psi_I>|, |I| odd"])
    return out


# ============================================================================ S2: 4D lattices with the N15 block map
def section_s2():
    rows = []
    cases = [((3, 3, 3, 3), (0, 1), "haar"), ((3, 3, 3, 3), (0, 1), "near_identity"),
             ((3, 3, 3, 3), None, "identity"), ((6, 3, 3, 3), (0, 5), "haar")]
    params = [(0.05, 1.0), (-0.005, 0.01), (-0.01, 1.0), (0.2, 1.0)]
    for shape, seam, kind in cases:
        lat = Lattice(shape, 3, seam)
        if kind == "haar":
            u = haar_su2(RNG, lat.V * 4)
        elif kind == "near_identity":
            u = near_identity_su2(RNG, lat.V * 4, 0.2)
        else:
            u = np.broadcast_to(np.eye(2, dtype=complex), (lat.V * 4, 2, 2)).copy()
        w = lat.seam_signs()[:, :, None, None] * adjoint(u.reshape(lat.V, 4, 2, 2))
        t = shifts(lat, w)
        Qsc = block_average(lat, w)
        Qf = lift(Qsc)
        Cf, Bf = cfull(3 * lat.V), bfull(3 * lat.V)
        g5f = np.kron(np.eye(3 * lat.V), G5)
        nf = 12 * lat.V
        plist = params if shape == (3, 3, 3, 3) else params[:1]
        for (m, a) in plist:
            D = dirac(t, m)
            M = D + a * (Qf.T @ Qf)
            gam = m + min(a, 1.0 / 54.0)
            H = (D + D.conj().T) / 2
            ReM = (M + M.conj().T) / 2
            lmin = float(np.linalg.eigvalsh(ReM)[0])
            Minv = np.linalg.inv(M)
            nMinv = float(np.linalg.norm(Minv, 2))
            ph, la = pf_dense(Cf @ M)
            phc, lac = pf_dense(Cf)
            sgn, ld = np.linalg.slogdet(M)
            ratio_phase = ph / phc
            # Gram on random index sets
            S = Minv @ np.linalg.inv(Cf)
            worst = 0.0
            for p in (2, 4, 6, 8, 10, 12, 16):
                for _ in range(40):
                    sel = np.sort(RNG.choice(nf, size=p, replace=False))
                    v = abs(pf(S[np.ix_(sel, sel)]))
                    worst = max(worst, v / nMinv ** (p / 2))
            # Schur complement inequality and the m > 0 propagation bound
            Dp = a * np.eye(Qf.shape[0]) - a * a * Qf @ Minv @ Qf.T
            SH = a * np.eye(Qf.shape[0]) - a * a * Qf @ np.linalg.inv(H + a * Qf.T @ Qf) @ Qf.T
            ReDp = (Dp + Dp.conj().T) / 2
            schur = float(np.linalg.eigvalsh(ReDp - (SH + SH.conj().T) / 2)[0])
            lDp = float(np.linalg.eigvalsh(ReDp)[0])
            row = {"shape": list(shape), "seam": None if seam is None else list(seam), "field": kind, "m": m, "a": a,
                   "dim": nf, "lambda_min(Re M)": lmin, "m + gamma_{3,a}": gam, "||M^-1||": nMinv,
                   "1/(m+gamma)": 1 / gam if gam > 0 else None,
                   "C_f M antisymmetric": mx(Cf @ M + (Cf @ M).T),
                   "conj(M) - B M B^-1": mx(M.conj() - Bf @ M @ Bf.T),
                   "M^dagger - gamma5 M gamma5": mx(M.conj().T - g5f @ M @ g5f),
                   "phase Pf(C_f M)/Pf(C_f)": [float(ratio_phase.real), float(ratio_phase.imag)],
                   "log Pf(C_f M)/Pf(C_f) - (1/2) log det M": float(la - lac - 0.5 * ld),
                   "max |Pf(S_II)| / ||M^-1||^(|I|/2) (280 random I, |I|<=16)": worst,
                   "lambda_min(Re D' - S_H)": schur, "lambda_min(Re D')": lDp,
                   "a m/(a+m)": a * m / (a + m) if m > 0 else None}
            rows.append(row)
            tag = f"S2 {shape} {kind} m={m} a={a}"
            check(tag + " (Q4) gap", lmin >= gam - 1e-12, [lmin, gam])
            check(tag + " ||M^-1|| <= 1/(m+gamma)", nMinv <= 1 / gam + 1e-9, [nMinv, 1 / gam])
            check(tag + " reality", row["conj(M) - B M B^-1"] < 1e-13, row["conj(M) - B M B^-1"])
            check(tag + " antisymmetry", row["C_f M antisymmetric"] < 1e-13, row["C_f M antisymmetric"])
            check(tag + " gamma5-hermiticity", row["M^dagger - gamma5 M gamma5"] < 1e-13, row["M^dagger - gamma5 M gamma5"])
            check(tag + " Pf ratio positive", abs(ratio_phase - 1) < 1e-9, row["phase Pf(C_f M)/Pf(C_f)"])
            check(tag + " Pf ratio = det^(1/2)", abs(row["log Pf(C_f M)/Pf(C_f) - (1/2) log det M"]) < 1e-8,
                  row["log Pf(C_f M)/Pf(C_f) - (1/2) log det M"])
            check(tag + " Gram bound", worst <= 1 + 1e-9, worst)
            check(tag + " accretive Schur complement", schur >= -1e-12, schur)
            if m > 0:
                check(tag + " Re D' >= a m/(a+m)", lDp >= a * m / (a + m) - 1e-12, [lDp, a * m / (a + m)])
    return rows


# ============================================================================ S3: rooted norm counterexample
def section_s3():
    out = []
    mu, w = 1.0, 0.2
    for V in (1, 2, 3):
        n = 4 * V
        g = Grass(n)
        Cf = cfull(V)
        A = mu * Cf
        W = {int(sum(1 << (4 * x + k) for k in range(4))): w for x in range(V)}
        Z0 = g.expneg(quad_terms(A))[g.N - 1]
        ZW = g.expneg(add_terms(quad_terms(A), W))[g.N - 1]
        ev = ZW / Z0
        h = mu ** -0.5
        Wd = terms_to_dense(g, W)
        out.append({"V": V, "<e^-W>": [ev.real, ev.imag], "(1+w/mu^2)^V": (1 + w / mu ** 2) ** V,
                    "|<e^-W>-1|": abs(ev - 1), "rooted ||W||_h": w * h ** 4, "e^{rooted}-1": math.exp(w * h ** 4) - 1,
                    "global |W|_h": g.gnorm(Wd, h), "e^{global}-1": math.exp(g.gnorm(Wd, h)) - 1})
        check(f"S3 closed form V={V}", abs(ev - (1 + w / mu ** 2) ** V) < 1e-13, ev)
        check(f"S3 global bound V={V}", abs(ev - 1) <= math.exp(g.gnorm(Wd, h)) - 1 + 1e-13, abs(ev - 1))
    check("S3 rooted bound violated at V=3", out[-1]["|<e^-W>-1|"] > out[-1]["e^{rooted}-1"], out[-1])
    closed = {V: (1 + w / mu ** 2) ** V - 1 for V in (4, 8, 16, 64)}
    return {"mu": mu, "w": w, "rows": out, "closed form (1+w/mu^2)^V - 1 for larger V": closed}


# ============================================================================ toy fine/coarse pair (colour 1)
def toy_links(rng, N0, trivial_space=False):
    """colour 1: O(1) = {+-1} links on the (N0,1,1,1) torus, antiperiodic seam at x_0 = N0 - 1;
    trivial_space: the self-loop links of directions 1, 2, 3 are +1."""
    w = rng.choice([-1.0, 1.0], size=(N0, 4))
    if trivial_space:
        w[:, 1:] = 1.0
    w[N0 - 1, 0] *= -1.0
    return w


def toy_shifts(w):
    N0 = w.shape[0]
    t = np.zeros((4, N0, N0))
    for x in range(N0):
        t[0, x, (x + 1) % N0] = w[x, 0]
        for mu in (1, 2, 3):
            t[mu, x, x] = w[x, mu]
    return t


def toy_Q(w):
    """centred block of the N0 = 3 (or 2) sites along time, normalized so that Q Q^T = 1 (colour 1)."""
    N0 = w.shape[0]
    if N0 == 3:
        row = np.array([1.0, w[0, 0], w[2, 0]]) / math.sqrt(3)   # Pi(0<-0), Pi(0<-1) = W_{0,0}, Pi(0<-2) = W_{2,0}^T
    else:
        row = np.array([1.0, w[0, 0]]) / math.sqrt(2)
    return row[None, :]


def kernel_terms(a, Acov, Qmat, nc, nf):
    """Omega of (a/2)(chi - Q psi)^T C Acov (chi - Q psi) on the joint generators (chi first, then psi)."""
    Cc = cfull(nc // 4)
    R = np.hstack([np.eye(nc), -Qmat])
    X = a * R.T @ (Cc @ Acov) @ R
    X = (X - X.T) / 2
    return quad_terms(X), pf(a * Cc @ Acov)


def toy_step(Zpsi_terms, rho, nf, Qfull, a, Acov=None):
    """Y(chi) = int dpsi K(chi, psi) Z(psi), Z = rho exp(-sum terms); chi: 4 generators (one coarse site);
    Qfull: 4 x nf real, spin-trivial."""
    nc = 4
    Acov = np.eye(nc) if Acov is None else Acov
    kt, nrm_k = kernel_terms(a, Acov, Qfull, nc, nf)
    gj = Grass(nc + nf)
    tot = add_terms(kt, embed_terms(Zpsi_terms, list(range(nc, nc + nf))))
    E = gj.exp_even({I: -c for I, c in tot.items()})
    Spsi = sum(1 << b for b in range(nc, nc + nf))
    Y = rho * gj.berezin(E, Spsi) / nrm_k
    return Y, gj, kt, nrm_k


def section_p1_c1():
    out = {}
    a = 1.0
    nf, nc = 12, 4
    gf, gc = Grass(nf), Grass(nc)
    Jf, Jc = JMap(gf, bfull(3)), JMap(gc, bfull(1))
    Cf, Cc = cfull(3), cfull(1)
    groups = [list(range(4 * x, 4 * x + 4)) + list(range(4 * ((x + 1) % 3), 4 * ((x + 1) % 3) + 4)) for x in range(3)]
    samples = []
    for s in range(4):
        w = toy_links(RNG, 3, trivial_space=(s > 0))
        t = toy_shifts(w)
        m = [0.1, 0.05, -0.05, 0.0][s]
        D = dirac(t, m)
        Q = toy_Q(w)
        Qf = lift(Q)
        M = D + a * Qf.T @ Qf
        lminM = float(np.linalg.eigvalsh((M + M.conj().T) / 2)[0])
        Gam = math.sqrt(np.linalg.norm(np.linalg.inv(M), 2))
        W = j_symmetrize(Jf, random_quartic(gf, RNG, 30, groups))
        Wd = terms_to_dense(gf, W)
        sc = 0.3 / gf.gnorm(Wd, Gam)
        W = {I: sc * c for I, c in W.items()}
        Wd = sc * Wd
        rho = math.exp(-RNG.uniform(0.5, 2.0))           # e^{-beta S_W(U)} stand-in, positive
        Zterms = add_terms(quad_terms(Cf @ D), W)
        Y, gj, kt, nrm_k = toy_step(Zterms, rho, nf, Qf, a)
        # normalization of the kernel: int dchi K = 1
        Kel = gj.exp_even({I: -c for I, c in kt.items()}) / nrm_k
        Schi = (1 << nc) - 1
        intK = gj.berezin(Kel, Schi)
        # integral identity int dchi Y = int dpsi Z
        Zpsi = rho * gf.exp_even({I: -c for I, c in Zterms.items()})
        lhs, rhs = Y[gc.N - 1], Zpsi[gf.N - 1]
        # body formula
        Ew = gf.exp_even({I: -c for I, c in add_terms(quad_terms(Cf @ M), W).items()})
        pfM = pf(Cf @ M)
        ev = Ew[gf.N - 1] / pfM
        f = pfM / pf(a * Cc) * ev
        # Gaussian case
        YG, _, _, _ = toy_step(quad_terms(Cf @ D), 1.0, nf, Qf, a)
        Dp = a * np.eye(4) - a * a * Qf @ np.linalg.inv(M) @ Qf.T
        target = gc.exp_even({I: -c for I, c in quad_terms(Cc @ Dp).items()})
        # log / quadratic part / reality of the output
        E1 = Y / Y[0]
        L1 = -gc.log_body1(E1)
        A1 = quad_part(L1, nc)
        D1 = np.linalg.inv(Cc) @ A1
        row = {"m": m, "links": w.tolist(), "lambda_min Re M": lminM, "Gamma": Gam, "|W|_Gamma": gf.gnorm(Wd, Gam),
               "rho": rho, "int dchi K - 1": mx(intK - gf.one()),
               "int dchi Y - int dpsi Z (relative)": abs(lhs - rhs) / abs(rhs),
               "body(Y) - rho f (relative)": abs(Y[0] - rho * f) / abs(rho * f),
               "f": [f.real, f.imag], "<e^-W>_M": [ev.real, ev.imag], "Pf(C_f M)/Pf(C_f)": (pfM / pf(Cf)).real,
               "Pf(C_f)/Pf(a C_c)": (pf(Cf) / pf(a * Cc)).real,
               "J_c(Y) - Y": mx(Jc(Y) - Y) / mx(Y), "J_c(log E) - log E": mx(Jc(L1) - L1),
               "conj(D1) - B D1 B^-1": mx(D1.conj() - bfull(1) @ D1 @ bfull(1).T),
               "W=0: Y/body - exp(-Omega_{C D'})": mx(YG / YG[0] - target),
               "exp(log E) - E": mx(gc.exp_dense(-L1) - E1)}
        samples.append((row, Y, D, Q, M, W, rho, Zterms, f))
        tag = f"P1 sample {s}"
        check(tag + " (Gamma) in toy", lminM > 0, lminM)
        check(tag + " kernel normalized", row["int dchi K - 1"] < 1e-12, row["int dchi K - 1"])
        check(tag + " integral identity", row["int dchi Y - int dpsi Z (relative)"] < 1e-12,
              row["int dchi Y - int dpsi Z (relative)"])
        check(tag + " body formula", row["body(Y) - rho f (relative)"] < 1e-12, row["body(Y) - rho f (relative)"])
        check(tag + " f > 0", f.real > 0 and abs(f.imag) < 1e-12 * abs(f), row["f"])
        check(tag + " Pf(C_f)/Pf(aC_c) > 0 (3 -> 1, even difference)", row["Pf(C_f)/Pf(a C_c)"] > 0,
              row["Pf(C_f)/Pf(a C_c)"])
        check(tag + " output J-invariant", row["J_c(Y) - Y"] < 1e-13, row["J_c(Y) - Y"])
        check(tag + " log E J-invariant", row["J_c(log E) - log E"] < 1e-12, row["J_c(log E) - log E"])
        check(tag + " B-reality of output quadratic part", row["conj(D1) - B D1 B^-1"] < 1e-12,
              row["conj(D1) - B D1 B^-1"])
        check(tag + " Gaussian case D'", row["W=0: Y/body - exp(-Omega_{C D'})"] < 1e-12,
              row["W=0: Y/body - exp(-Omega_{C D'})"])
        check(tag + " exp(log E) = E", row["exp(log E) - E"] < 1e-12, row["exp(log E) - E"])
    out["P1 exact step, toy (3,1,1,1) -> 1 site, colour 1"] = [r[0] for r in samples]

    # average over a real probability measure in U (four samples, positive weights)
    p = RNG.uniform(0.2, 1.0, size=4)
    p /= p.sum()
    Zp = sum(pi * smp[1] for pi, smp in zip(p, samples))
    nu = np.array([pi * smp[6] * smp[8].real for pi, smp in zip(p, samples)])
    zs = mx(Zp)
    out["P1 average"] = {"weights": p.tolist(), "body": [Zp[0].real, Zp[0].imag],
                         "J_c(Z') - Z' (relative)": mx(Jc(Zp) - Zp) / zs,
                         "nu": (nu / nu.sum()).tolist(), "body - sum p rho f (relative)": abs(Zp[0] - nu.sum()) / abs(Zp[0])}
    check("P1 averaged output J-invariant", mx(Jc(Zp) - Zp) / zs < 1e-13, mx(Jc(Zp) - Zp) / zs)
    check("P1 averaged body positive", Zp[0].real > 0 and abs(Zp[0].imag) < 1e-13 * abs(Zp[0]), Zp[0])
    check("P1 averaged body = sum p rho f", abs(Zp[0] - nu.sum()) / abs(Zp[0]) < 1e-12, abs(Zp[0] - nu.sum()))

    # ---- C1 (i): convolution formula on chi (4) + eta (4) + psi (8)
    w2 = toy_links(RNG, 2)
    Q1 = lift(toy_Q(w2))                                  # 4 x 8
    q2 = -0.9
    Q2 = q2 * np.eye(4)
    g16 = Grass(16)
    Cc4 = cfull(1)
    X2 = a * np.hstack([np.eye(4), -Q2]).T @ Cc4 @ np.hstack([np.eye(4), -Q2])        # on (chi, eta)
    X1 = a * np.hstack([np.eye(4), -Q1]).T @ Cc4 @ np.hstack([np.eye(4), -Q1])        # on (eta, psi)
    t2 = quad_terms(X2, list(range(0, 8)))
    t1 = quad_terms(X1, list(range(4, 16)))
    E = g16.exp_even({I: -c for I, c in add_terms(t2, t1).items()}) / (pf(a * Cc4) * pf(a * Cc4))
    Seta = sum(1 << b for b in range(4, 8))
    lhs = g16.berezin(E, Seta)                             # element of G(chi, psi), 12 generators
    Acomp = np.linalg.inv(np.eye(4) + Q2 @ Q2.T)
    Qcomp = Q2 @ Q1
    kt, nk = kernel_terms(a, Acomp, Qcomp, 4, 8)
    g12 = Grass(12)
    rhs = g12.exp_even({I: -c for I, c in kt.items()}) / nk
    intK = g12.berezin(rhs, (1 << 4) - 1)
    out["C1 convolution"] = {"Q1 row (site, colour)": Q1[0, ::4].real.tolist(), "q2": q2, "A_2": float(Acomp[0, 0]),
                             "int deta K2 K1 - K_comp": mx(lhs - rhs) / mx(rhs),
                             "int dchi K_comp - 1": mx(intK - Grass(8).one())}
    check("C1 convolution formula", out["C1 convolution"]["int deta K2 K1 - K_comp"] < 1e-13,
          out["C1 convolution"]["int deta K2 K1 - K_comp"])
    check("C1 composed kernel normalized", out["C1 convolution"]["int dchi K_comp - 1"] < 1e-13,
          out["C1 convolution"]["int dchi K_comp - 1"])

    # ---- C1 (ii): sequential = one-shot, body after each sub-step (fine 3 sites -> 1 -> 1)
    rows = []
    for k, (row, Y1, D, Q, M, W, rho, Zterms, f1) in enumerate(samples):
        Qf = lift(Q)
        rho1 = Y1[0].real
        E1 = Y1 / Y1[0]
        L1 = -gc.log_body1(E1)
        A1 = quad_part(L1, 4)
        D1 = np.linalg.inv(Cc) @ A1
        W1 = L1.copy()
        for i in range(4):
            for j in range(i + 1, 4):
                W1[(1 << i) | (1 << j)] = 0.0
        M2 = D1 + a * Q2.T @ Q2
        lmin2 = float(np.linalg.eigvalsh((M2 + M2.conj().T) / 2)[0])
        # second sub-step on eta (4) -> chi (4), 8 generators
        g8 = Grass(8)
        kt2, nk2 = kernel_terms(a, np.eye(4), Q2, 4, 4)
        Zeta_terms = {I: c for I, c in enumerate(L1) if I != 0 and abs(c) > 0}
        E2 = g8.exp_even({I: -c for I, c in add_terms(kt2, embed_terms(Zeta_terms, [4, 5, 6, 7])).items()})
        Y2 = rho1 * g8.berezin(E2, sum(1 << b for b in range(4, 8))) / nk2
        Ew2 = gc.exp_even({I: -c for I, c in add_terms(quad_terms(Cc @ M2), {int(I): W1[I] for I in np.nonzero(W1)[0]}).items()})
        pfM2 = pf(Cc @ M2)
        ev2 = Ew2[gc.N - 1] / pfM2
        f2 = pfM2 / pf(a * Cc) * ev2
        # one shot with the composed kernel: mean Q2 Q1, covariance factor A = (1 + Q2 Q2^T)^-1
        Acomp = np.linalg.inv(np.eye(4) + Q2 @ Q2.T)
        kt, nk = kernel_terms(a, Acomp, Q2 @ Qf, 4, 12)
        gj = Grass(16)
        Eone = gj.exp_even({I: -c for I, c in add_terms(kt, embed_terms(Zterms, list(range(4, 16)))).items()})
        Yone = rho * gj.berezin(Eone, sum(1 << b for b in range(4, 16))) / nk
        # one-shot body formula with the composed kernel and its Gaussian part
        Qc = Q2 @ Qf
        Mb = D + a * Qc.T @ Acomp @ Qc
        lminb = float(np.linalg.eigvalsh((Mb + Mb.conj().T) / 2)[0])
        Eb = gf.expneg(add_terms(quad_terms(Cf @ Mb), W))
        pfMb = pf(Cf @ Mb)
        evb = Eb[gf.N - 1] / pfMb
        fb = pfMb / pf(a * Cc @ Acomp) * evb
        EG = gj.expneg(add_terms(kt, embed_terms(quad_terms(Cf @ D), list(range(4, 16)))))
        YG = gj.berezin(EG, sum(1 << b for b in range(4, 16)))
        Dpb = a * Acomp - a * a * Acomp @ Qc @ np.linalg.inv(Mb) @ Qc.T @ Acomp
        r = {"sample": k, "rho^(1)/rho = f^(1)": rho1 / rho, "f^(1) formula": f1.real,
             "lambda_min Re M^(2)": lmin2, "f^(2)": [f2.real, f2.imag], "rho^(2)": Y2[0].real,
             "rho^(2) - rho^(1) f^(2) (relative)": abs(Y2[0] - rho1 * f2) / abs(Y2[0]),
             "sequential - one-shot (relative)": mx(Y2 - Yone) / mx(Yone),
             "J_c(Y2) - Y2": mx(Jc(Y2) - Y2) / mx(Y2),
             "lambda_min Re M_bold (one-shot)": lminb, "f_bold": [fb.real, fb.imag],
             "rho^(2) - rho f_bold (relative)": abs(Y2[0] - rho * fb) / abs(Y2[0]),
             "f^(1) f^(2) - f_bold (relative)": abs(f1 * f2 - fb) / abs(fb),
             "W=0 one-shot: Y/body - exp(-Omega_{C D'_bold})": mx(YG / YG[0] - gc.expneg(quad_terms(Cc @ Dpb)))}
        check(f"C1 sample {k} one-shot body formula", r["rho^(2) - rho f_bold (relative)"] < 1e-12,
              r["rho^(2) - rho f_bold (relative)"])
        check(f"C1 sample {k} one-shot Gaussian D'", r["W=0 one-shot: Y/body - exp(-Omega_{C D'_bold})"] < 1e-12,
              r["W=0 one-shot: Y/body - exp(-Omega_{C D'_bold})"])
        check(f"C1 sample {k} (Gamma) one-shot", lminb > 0, lminb)
        rows.append(r)
        tag = f"C1 sample {k}"
        check(tag + " (Gamma_2)", lmin2 > 0, lmin2)
        check(tag + " body after sub-step 1 positive", rho1 > 0, rho1)
        check(tag + " body after sub-step 2 = rho1 f2", r["rho^(2) - rho^(1) f^(2) (relative)"] < 1e-12,
              r["rho^(2) - rho^(1) f^(2) (relative)"])
        check(tag + " f2 > 0", f2.real > 0 and abs(f2.imag) < 1e-12 * abs(f2), r["f^(2)"])
        check(tag + " sequential = one-shot", r["sequential - one-shot (relative)"] < 1e-12,
              r["sequential - one-shot (relative)"])
        check(tag + " output J-invariant", r["J_c(Y2) - Y2"] < 1e-13, r["J_c(Y2) - Y2"])
    out["C1 two sub-steps"] = rows
    return out


# ============================================================================ main
def main():
    OUT["R1 spin algebra"] = section_r1()
    r2, g, J, Jrev = section_r2()
    OUT["R2 the map J"] = r2
    OUT["R3/R4/S1 one site, 12 generators"] = section_r3_r4_s1(g, J, Jrev)
    OUT["S2 4D lattices, N15 block map"] = section_s2()
    OUT["S3 rooted-norm counterexample"] = section_s3()
    OUT["P1/C1 toy step and composition"] = section_p1_c1()
    OUT["assertions"] = {"total": len(ASSERTIONS), "passed": sum(a["passed"] for a in ASSERTIONS)}
    OUT["runtime_seconds"] = round(time.time() - T_START, 1)
    OUT["assertion_list"] = [[a["name"], a["passed"]] for a in ASSERTIONS]

    def conv(o):
        if isinstance(o, dict):
            return {str(k): conv(v) for k, v in o.items()}
        if isinstance(o, (list, tuple)):
            return [conv(v) for v in o]
        if isinstance(o, (np.floating, np.integer)):
            return o.item()
        if isinstance(o, (complex, np.complexfloating)):
            return [float(o.real), float(o.imag)]
        if isinstance(o, np.ndarray):
            return conv(o.tolist())
        return o

    path = Path(__file__).with_name("body_soul_verification.json")
    path.write_text(json.dumps(conv(OUT), indent=1))
    print(f"{OUT['assertions']['passed']}/{OUT['assertions']['total']} assertions passed, "
          f"{OUT['runtime_seconds']} s, wrote {path.name}")


if __name__ == "__main__":
    main()
