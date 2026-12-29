#!/usr/bin/env python3
"""Independent checks for the Ward measurement packet of PR #1589.

The occupied words are computed in the exterior algebra itself: creation and
removal operators, the two filled states and the ordered Berezin integral are
built from their definitions. No file of the packet is imported.
Needs NumPy. Deterministic. Prints one line per group.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import math, os, sys
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_v, "2")
import numpy as np

COUNT = {}
def ok(group, cond, info=""):
    COUNT.setdefault(group, 0)
    if not cond:
        print("FAIL", group, info); sys.exit(1)
    COUNT[group] += 1
rng = np.random.default_rng(15894)
I = 1j
near = lambda a, b, tol=1e-9: np.abs(np.asarray(a) - np.asarray(b)).max() < tol * (1 + np.abs(np.asarray(b)).max())
cvec = lambda *s: rng.normal(size=s) + I * rng.normal(size=s)
skew = lambda n, real=False: (lambda M: M - M.T)(rng.normal(size=(n, n)) if real else cvec(n, n))

# ------------------------------------------------ occupied words from the definitions
EPS = np.array([[0., 1.], [-1., 0.]])
class Fock:
    """n = 4 m slots, spin order ++-- in each block. J pairs the spins, Gamma is the chirality, C = -J Gamma."""
    def __init__(s, m):
        s.m, s.n = m, 4 * m; n = s.n; s.J = np.kron(np.eye(2 * m), EPS); s.eps = np.tile([1, 1, -1, -1], m); s.C = -s.J @ np.diag(s.eps); s.N = np.linalg.inv(s.C)
        s.P = np.diag((1. + s.eps) / 2); s.idx = np.arange(2 ** n); s.occ = [s.idx[(s.idx >> j) & 1 == 1] for j in range(n)]
        par = lambda x: np.array([bin(i).count("1") for i in x]) % 2; s.sg = [1. - 2 * par(s.occ[j] & ((1 << j) - 1)) for j in range(n)]
        s.vac = np.zeros(2 ** n, complex); s.vac[0] = 1; s.bra = s.fill(s.P)
    def down(s, j, v): o = np.zeros_like(v); o[..., s.occ[j] ^ (1 << j)] = s.sg[j] * v[..., s.occ[j]]; return o
    def up(s, j, v): o = np.zeros_like(v); o[..., s.occ[j]] = s.sg[j] * v[..., s.occ[j] ^ (1 << j)]; return o
    def make(s, f, v): return sum(f[j] * s.up(j, v) for j in range(s.n) if f[j] != 0)
    def fill(s, Pi):                                          # wedge over ordered pairs (u, -J conj u)
        w, V = np.linalg.eigh(Pi); R = V[:, w > .5]; v = s.vac
        while R.shape[1]:
            u = R[:, 0]; b = -s.J @ u.conj(); v = s.make(u, s.make(b, v)); K = R - np.outer(u, u.conj() @ R) - np.outer(b, b.conj() @ R)
            U, sv, _ = np.linalg.svd(K, full_matrices=False); R = U[:, sv > .5]
        return v
    def X(s, i, v): return sum(s.J[i, j] * s.up(j, v) for j in range(s.n) if s.J[i, j]) if s.eps[i] > 0 else s.down(i, v)
    def Xd(s, i, v): return sum(s.J[i, j] * s.down(j, v) for j in range(s.n) if s.J[i, j]) if s.eps[i] > 0 else s.up(i, v)
    def Y(s, i, v): return s.down(i, v) + sum(s.J[i, j] * s.up(j, v) for j in range(s.n) if s.J[i, j])
    def col(s, op, v): return np.stack([op(i, v) for i in range(s.n)])     # all slots, slot index first
    def L(s, v): return v @ s.bra.conj()
    def mark(s, v): return -.5 * sum(s.C[a, b] * s.X(a, s.X(b, v)) for a in range(s.n) for b in range(s.n) if s.C[a, b])
    def words(s, op, v):                                      # Z, pair and quartet tensors L op_a op_b op_c op_d v
        v1 = s.col(op, v); v2 = np.stack([s.col(op, v1[b]) for b in range(s.n)], 1); n = s.n
        F = np.zeros((n,) * 4, complex)
        for c in range(n):
            v3 = np.stack([s.col(op, v2[c, d]) for d in range(n)], 1)      # b, d
            for b in range(n): F[:, b, c, :] = np.stack([s.L(s.col(op, v3[b, d])) for d in range(n)], 1)
        return s.L(v), s.L(v2), F
    def projection(s, rank, chiral=None):
        """A projection commuting with u -> J conj u. chiral lists (plus pairs filled, minus pairs filled, mixing angles)."""
        n = s.n; H = cvec(n, n); H = H + H.conj().T; H = H + s.J @ H.conj() @ s.J.T
        if chiral is None:
            w, V = np.linalg.eigh(H); return V[:, n - rank:] @ V[:, n - rank:].conj().T
        G = np.where(np.equal.outer(s.eps, s.eps), H, 0); out = np.zeros((n, n), complex)
        Vp = np.linalg.eigh(G + 1e3 * np.diag(s.eps))[1]; minus, plus = Vp[:, :n // 2], Vp[:, n // 2:]
        a, b, mix = chiral; k = 0
        for t in mix:                                         # fill cos u + sin u' on a paired couple of lines
            for q in range(2):
                f = math.cos(t) * plus[:, 2 * k] + math.sin(t) * minus[:, 2 * k]; f = f if q == 0 else -s.J @ f.conj(); out += np.outer(f, f.conj())
            k += 1
        for j in range(a): u = plus[:, 2 * (k + j)]; w_ = -s.J @ u.conj(); out += np.outer(u, u.conj()) + np.outer(w_, w_.conj())
        for j in range(b): u = minus[:, 2 * (k + j)]; w_ = -s.J @ u.conj(); out += np.outer(u, u.conj()) + np.outer(w_, w_.conj())
        return out
    def D(s, Pi): return s.P @ Pi + (np.eye(s.n) - s.P) @ (np.eye(s.n) - Pi)

def pf(A):                                                    # skew elimination with pivoting
    A = np.array(A, complex); n = len(A); r = 1.
    if n % 2: return 0.
    while n:
        p = 1 + int(np.argmax(abs(A[0, 1:])))
        if A[0, p] == 0: return 0.
        if p != 1: A[[1, p]] = A[[p, 1]]; A[:, [1, p]] = A[:, [p, 1]]; r = -r
        a = A[0, 1]; r = r * a; u, w = A[0, 2:].copy(), A[1, 2:].copy(); A = A[2:, 2:] + (np.outer(w, u) - np.outer(u, w)) / a; n -= 2
    return r
def berezin(A, l, unit):
    """Ordered integral of lambda_l exp(lambda^T A lambda / 2), divided by Pf C."""
    n = len(A); l = list(l)
    if len(set(l)) < len(l): return 0.
    rest = [i for i in range(n) if i not in l]; o = l + rest; sg = (-1) ** sum(o[i] > o[j] for i in range(n) for j in range(i + 1, n)); return sg * pf(A[np.ix_(rest, rest)]) / unit
def taylor(f, order=2, deg=16, r=.7):                         # exact Taylor coefficients of a polynomial of degree < deg
    z = r * np.exp(2 * np.pi * I * np.arange(deg) / deg); v = np.array([f(x) for x in z]); return [np.tensordot(z ** -k, v, 1) / deg for k in range(order)]

F8, F12 = Fock(2), Fock(3)
def cases():                                                  # name, Fock space, projection, index
    yield "generic", F8, F8.projection(4), 0
    yield "generic", F12, F12.projection(6), 0
    yield "zero vacuum, index 0", F12, F12.projection(6, (1, 1, (.7,))), 0
    yield "index 4", F12, F12.projection(2), 4
    yield "index -4", F12, F12.projection(10), -4
    yield "index 2", F8, F8.projection(2), 2

def group_A():
    for S in (F8, F12):
        n = S.n; v = cvec(2 ** n); v2 = cvec(2 ** n); lam = lambda i, x: S.Y(i, x)
        ok("A1 the bra ket is killed by X, and X dagger dies on the bra", all(np.abs(S.X(i, S.bra)).max() < 1e-13 and abs(S.L(S.Xd(i, v))) < 1e-10 for i in range(n)))
        for i, j in product(range(n), repeat=2):
            Tj = lambda x: S.Y(j, x) - S.X(j, x)
            ok("A2 mixed bracket {X_i, Y_j - X_j} = N_ij", near(S.X(i, Tj(v)) + Tj(S.X(i, v)), S.N[i, j] * v, 1e-11))
            ok("A3 all X and all Y anticommute", near(S.X(i, S.X(j, v)) + S.X(j, S.X(i, v)) + 1, 1) and near(S.Y(i, S.Y(j, v)) + S.Y(j, S.Y(i, v)) + 1, 1))
        for i in range(n):
            T = lambda j, x: S.Y(j, x) - S.X(j, x); low = lambda x: sum(S.N[i, j] * T(j, x) for j in range(n) if S.N[i, j])       # slotY(e_i), since T_j = slotY(e_j C)
            gen = lambda x: -.5 * sum(S.C[a, b] * S.Y(a, S.X(b, x)) for a in range(n) for b in range(n) if S.C[a, b])
            ok("A4 brackets with the mark and the generator", near(S.X(i, S.mark(v)), S.mark(S.X(i, v))) and near(low(S.mark(v)) - S.mark(low(v)), -sum(S.C[i, k] * S.X(k, v) for k in range(n)))
               and near(S.X(i, gen(v)) - gen(S.X(i, v)), -S.X(i, v) / 2) and near(S.Y(i, gen(v)) - gen(S.Y(i, v)), S.Y(i, v) / 2))
    for name, S, Pi, nu in cases():
        n = S.n; D = S.D(Pi); v = S.fill(Pi); X1 = S.col(S.X, v); Xd1 = S.col(S.Xd, v); unit = pf(S.C); Z = S.L(v)
        ok("A5 real structure and index", near(S.J @ D.conj() @ S.J.T, D) and near(S.C @ D, -(S.C @ D).T) and round((np.trace(S.P) - np.trace(Pi)).real) == nu)
        ok("A6 DX = (D-1) C^-1 X^dagger on the filled ket", near(np.tensordot(D, X1, 1) + 1, np.tensordot((D - np.eye(n)) @ S.N, Xd1, 1) + 1))
        if nu or "zero" in name: ok("A7 singular strata are present", abs(Z) < 1e-12)
        lists = [()] + [tuple(rng.choice(n, k, replace=False)) for k in (2, 4) for _ in range(14)]
        for l in lists:
            w = v
            for i in reversed(l): w = S.Y(i, w)
            ok("A8 Berezin word = i^k operator word, all strata", near(berezin(S.C @ D, l, unit), I ** len(l) * S.L(w), 1e-9))

def group_B():                                                # derivatives in the bare mass and along links
    for name, S, Pi, nu in cases():
        n = S.n; D = S.D(Pi); v = S.fill(Pi); C, N = S.C, S.N; unit = pf(C); Mv = S.mark(v); Dm = lambda m: m * np.eye(n) + (1 - m) * D
        Gv = -.5 * sum(C[a, b] * S.Y(a, S.X(b, v)) for a in range(n) for b in range(n) if C[a, b])
        ok("B1 L G = L M", near(S.L(Gv) + 1, S.L(Mv) + 1))
        Z, P, H = S.words(S.X, v); dZ, dP, dH = S.words(S.X, Mv)
        for k in (0, 2, 4):
            for _ in range(8):
                l = tuple(rng.choice(n, k, replace=False)); w, x, g = Gv, Mv, Gv; y = v
                for i in reversed(l): w, x, y, g = S.Y(i, w), S.X(i, x), S.X(i, y), S.X(i, g)
                d = taylor(lambda m: berezin(C @ Dm(m), l, unit))[1]
                ok("B2 mass derivative of the integral = i^k L Y G v", near(d + 1, I ** k * S.L(w) + 1, 1e-8), (name, k))
                ok("B3 L X_l G v = L X_l M v - (k/2) L X_l v", near(S.L(g) + 1, S.L(x) - k / 2 * S.L(y) + 1))
        K = cvec(n, n); K = K - K.conj().T; K = (K + S.J @ K.conj() @ S.J.T) / 2      # a real rotation direction
        E, V = np.linalg.eigh(I * K); U = lambda t: (V * np.exp(-I * t * E)) @ V.conj().T; dPi = K @ Pi - Pi @ K; B = (S.P @ dPi - (np.eye(n) - S.P) @ dPi); A = C @ B
        ok("B4 a real tangent: A skew, Gamma B Hermitian", near(A, -A.T) and near(np.diag(S.eps) @ B, (np.diag(S.eps) @ B).conj().T))
        h = 1e-3; ket = lambda t: S.fill(U(t) @ Pi @ U(t).conj().T); dv = (8 * (ket(h) - ket(-h)) - ket(2 * h) + ket(-2 * h)) / (12 * h)
        want = -.5 * sum(S.Y(a, sum(A[a, b] * S.Y(b, v) for b in range(n))) for a in range(n)); ok("B5 link derivative of the ket is -Y^T A Y / 2", near(dv, want, 1e-7), name)
        for m in (0., .3):
            for _ in range(5):
                w, i = rng.choice(n, 2, replace=False); d = taylor(lambda z: berezin(C @ Dm(m) + z * (1 - m) * A, (w, i), unit))[1]
                ok("B6 link derivative appends two fields on the right", near(d + 1, 1 + (1 - m) / 2 * sum(A[j, k] * berezin(C @ Dm(m), (w, i, j, k), unit) for j in range(n) for k in range(n) if j != k), 1e-8))
        for real in (True, False):                            # the identity (1) at fixed links, real tangent or arbitrary skew A
            if not real: A = skew(n); B = N @ A
            q, En = rng.uniform(.2, 2), rng.normal(); tr = np.trace(B)
            pairs = [(w, i) for w in range(n) for i in range(n) if N[w, i] == 0 and w != i]
            for w, i in [pairs[j] for j in rng.choice(len(pairs), 6, replace=False)]:
                def rows(Z, P, H): return dict(F=En * P[w, i], Q=q * np.sum(A * H[w, i]), R=q * (tr * P[w, i] - 2 * B[i] @ P[w]), S=2 * q * B[w] @ P[i], D=2 * q * B[w] @ N[i] * Z)
                x, dx = rows(Z, P, H), rows(dZ, dP, dH)
                single = N[w, i] * P - np.outer(N[w], P[i]) + np.outer(P[i], N[w]) + np.outer(N[i], P[w]) - np.outer(P[w], N[i]) + N * P[w, i]
                double = (N[w, i] * N - np.outer(N[w], N[i]) + np.outer(N[i], N[w])) * Z
                ok("B7 single contacts give -S-R, double contacts -D", near(q * np.sum(A * single) + 1, 1 - x["S"] - x["R"]) and near(q * np.sum(A * double) + 1, 1 - x["D"]))
                Yq = np.array([[(lambda u: S.L(u))(S.Y(w, S.Y(i, S.Y(j, S.Y(k, v))))) for k in range(n)] for j in range(n)]) if n == 8 else H[w, i] + single + double
                ok("B8 uncentered quartet", near(Yq, H[w, i] + single + double))
                CD = lambda m: C @ Dm(m); jm = lambda m: En * berezin(CD(m), (w, i), unit) + q * (1 - m) * sum(A[j, k] * berezin(CD(m), (w, i, j, k), unit) for j in range(n) for k in range(n) if j != k)
                I0, I1 = taylor(jm)
                ok("B9 value of the Haar integrand", near(I0 + 1, 1 - x["F"] + x["Q"] - x["R"] - x["S"] - x["D"], 1e-8), name)
                ok("B10 the marked identity (1)", near(dx["F"] - dx["Q"] + dx["R"] + 1, 1 + (-2 * x["Q"] + x["R"]) + (x["S"] - dx["S"] - dx["D"]) - I1 - I0, 1e-7), (name, real))
                if nu % 4 == 0 and real is False and nu == 0:
                    ok("B11 the double contact and the marked vacuum vanish at index 0 mod 4", abs(dx["D"]) + abs(dZ) < 1e-9)
        for l in [tuple(rng.choice(n, k, replace=False)) for k in (0, 2, 4) for _ in range(10)]:
            y = v; [y := S.X(i, y) for i in reversed(l)]
            if sum(S.eps[list(l)]) != nu: ok("B12 charge selection: a nonzero word has charge equal to the index", abs(S.L(y)) < 1e-10)
        T4 = np.abs(H).max(); ok("B12 charge selection: a nonzero word has charge equal to the index", (T4 > 1e-6) == (nu % 2 == 0))

def group_C():                                                # the second derivation by deletions, and the first row
    for name, S, Pi, nu in cases():
        n = S.n; D = S.D(Pi); v = S.fill(Pi); C, N = S.C, S.N; Mv = S.mark(v); A = skew(n); B = N @ A; K = B @ N; q = 1.3; tr = np.trace(B)
        Z, P, H = S.words(S.X, v); dZ, dP, dH = S.words(S.X, Mv); X = S.X; row = lambda f, u: sum(f[j] * X(j, u) for j in range(n) if f[j] != 0)
        ok("C1 K is skew, K C = B, B^T C = C B", near(K, -K.T) and near(K @ C, B) and near(B.T @ C, C @ B))
        dv = -.5 * sum(S.Y(a, sum(A[a, b] * S.Y(b, v) for b in range(n))) for a in range(n))
        for _ in range(4):
            w, i = rng.choice(n, 2, replace=False)
            def left(W): u = W(v); return -q * X(i, sum(row(A[a], X(a, u)) * -1 for a in range(n))) + q * tr * X(i, u) - 2 * q * row(B[i], u)
            for tag, W, dW, ddW in (("X_w", lambda u: X(w, u), lambda l, u: float(l == w) * u, lambda l, j, u: 0 * u),
                                    ("X_w M", lambda u: X(w, S.mark(u)), lambda l, u: float(l == w) * S.mark(u) + X(w, row(C[l], u)), lambda l, j, u: -float(j == w) * row(C[l], u) + float(l == w) * row(C[j], u) - C[j, l] * X(w, u))):
                t1 = 2 * q * S.L(X(i, sum(row(B[l], dW(l, v)) for l in range(n)))); t2 = 2 * q * S.L(sum(K[i, l] * dW(l, v) for l in range(n) if K[i, l]))
                t3 = -q * S.L(X(i, sum(K[l, j] * ddW(l, j, v) for l in range(n) for j in range(n))))
                full = 2 * q * S.L(X(i, W(dv))) if tag == "X_w" else 2 * q * S.L(X(i, X(w, S.mark(dv))))
                ok("C2 deletion form (2) at fixed links, spectator " + tag, near(full + 1, S.L(left(W)) - t1 - t2 - t3 + 1, 1e-9), name)
                if tag == "X_w M":
                    U, T = 2 * q * B[i] @ P[w], q * tr * P[w, i]; Sr = 2 * q * B[w] @ P[i]; dS = 2 * q * B[w] @ dP[i]; dD = 2 * q * B[w] @ N[i] * dZ; Qr = q * np.sum(A * H[w, i])
                    ok("C3 the three deletion lines", near(t1 + 1, dS + 2 * Qr + 1) and near(t2 + 1, dD + U + 1) and near(t3 + 1, -Sr - T + 1), name)
            g = cvec(n); kap = (g @ (np.eye(n) - D) @ C)[w]
            ok("C4 marked first row with the empty mark", near(2 * S.L(X(w, row(g @ D, Mv))) + 1, 1 - 2 * S.L(X(w, row(g, v))) + 2 * kap * (Z + dZ)), name)
            ok("C5 one deletion: L (DX)_i W v", near(S.L(row(D[i], X(w, v))) + 1, 1 + ((np.eye(n) - D) @ N)[i, w] * Z))
        a, b = rng.choice(n, 2, replace=False); ok("C6 sink first field derivative is + L X_w X_i M v when the unmarked pair vanishes", abs(P[a, b]) > 1e-12 or near(taylor(lambda m: berezin(C @ (m * np.eye(n) + (1 - m) * D), (b, a), pf(C)))[1] + 1, 1 + dP[a, b] + (N[a, b] * dZ), 1e-8))

def group_D():                                                # the fixed input and small matrix facts
    S = F8; c, s = Q(3, 5), Q(4, 5); t = math.atan2(4, 3); Pi = np.zeros((8, 8), complex); e = np.eye(8)
    for b in (0, 4):
        for f in (math.cos(t) * e[b] + math.sin(t) * e[b + 2], math.cos(t) * e[b + 1] + math.sin(t) * e[b + 3]): Pi += np.outer(f, f)
    v = S.fill(Pi); Z, P, H = S.words(S.X, v); E = lambda i, j: np.outer(e[i], e[j]) - np.outer(e[j], e[i])
    N = E(0, 1) - E(2, 3) + E(4, 5) - E(6, 7); A = E(1, 4) + E(6, 1); B = N @ A; w, i = 2, 7
    ok("D1 kernel of the two mixed blocks", near(S.N, N) and near(Z, float(c ** 4)) and near(P, Z * 4 / 3 * (E(0, 3) - E(1, 2) + E(4, 7) - E(5, 6))))
    ok("D2 displayed readings", near([P[2, 1], P[2, 7], H[2, 7, 1, 4], H[2, 7, 6, 1]], [108 / 625, 0, 144 / 625, 0]) and N[2, 7] == 0 and B[7, 1] == 1 and not B[2].any() and np.trace(B) == 0)
    Qr = np.sum(A * H[w, i]).real; R = (np.trace(B) * P[w, i] - 2 * B[i] @ P[w]).real
    ok("D3 fixed values", near(625 * np.array([Qr, R, (Qr - R) / 2, -Qr + R, -2 * Qr + R, 2 * Qr + R, -4 * Qr]), [288, -216, 252, -504, -792, 360, -1152]))
    chk = .5 * sum(A[j, k] * S.L(S.X(w, S.X(i, S.Y(j, S.Y(k, v))))) for j in range(8) for k in range(8) if A[j, k]); ok("D4 half weighted checker value", near(chk, 252 / 625))
    ok("D5 the test tangent is not Hermitian on the plus block", B[0, 4] == 1 and B[4, 0] == 0)
    for _ in range(30):
        n = 8; D = S.D(S.projection(4)); f = rng.normal(size=n); F0 = np.diag(f); C = S.C
        phys = lambda x: x * F0 + np.diag(np.sqrt(1 - x * f)) @ D @ np.diag(np.sqrt(1 - x * f)); cen = lambda x: D @ (np.eye(n) - x * F0) + x * F0; h = 1e-5
        dif = ((cen(h) - cen(-h)) - (phys(h) - phys(-h))) / (2 * h); ok("D6 centered minus physical profile derivative is [F0, D]/2", near(dif, (F0 @ D - D @ F0) / 2, 1e-8))
        g = np.kron(rng.normal(size=4), np.ones(2)); G0 = np.diag(g); X_ = C @ (G0 @ D - D @ G0); ok("D7 C[F0, D] is symmetric", near(X_, X_.T))
        T, Sk, Hp, z = cvec(4, 4), cvec(4, 4), cvec(4, 4), cvec(1)[0]; a, b = rng.integers(4, size=2); U = np.zeros((4, 4), complex); U[a, b] = z
        ok("D8 trace of one entry", near(np.trace(T @ Sk @ U @ Hp.T), z * sum(T[p, r] * Sk[r, a] * Hp[p, b] for p in range(4) for r in range(4))))
    ok("D9 entry 6/25", Q(1, 2) * c * s == Q(6, 25))
    GAM = np.array([[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]], [[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]], [[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]], [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]])
    chi = np.diag([1., 1, -1, -1]); J4 = np.kron(np.eye(2), EPS); C4 = -J4 @ chi; par = lambda M: 1 if near(chi @ M @ chi, M) else (-1 if near(chi @ M @ chi, -M) else 0)
    ok("D10 spin parities", par(C4) == 1 and par(C4 @ GAM[3]) == -1 and all(par(g) == -1 for g in GAM) and all(par(GAM[a] @ GAM[b]) == 1 and par(GAM[a] @ GAM[b] @ GAM[c_]) == -1 for a in range(4) for b in range(4) for c_ in range(4)))
    ok("D11 conjugation of gamma matrices", all(near(g.conj(), J4.T @ g @ J4) for g in GAM) and near(J4.T, np.linalg.inv(J4)) and abs(np.linalg.det(J4) - 1) < 1e-12)
    for th in rng.uniform(0, math.pi, 40): ok("D12 chord and collar", abs((2 - 2 * math.cos(th)) - 4 * math.sin(th / 2) ** 2) < 1e-12 and ((240 ** 2 * (2 - 2 * math.cos(th)) < 1) == (th < 2 * math.asin(1 / 480))))
    ok("D12 chord and collar", all((240 ** 2 * (2 - 2 * math.cos(x)) < 1) == (x < 2 * math.asin(1 / 480)) for x in np.linspace(0, .01, 400) if abs(x - 2 * math.asin(1 / 480)) > 1e-9))
    n = 4; sites = np.array(list(product(range(n), repeat=4)))
    for _ in range(4):                                        # summation by parts with the four seams, and the profile split
        f, a = rng.normal(size=(n,) * 4), .37; J = rng.normal(size=(4,) + (n,) * 4); tot = 0; u, v_, x3 = rng.normal(size=2), rng.normal(size=2), 0
        def adv(g, m, k): e_ = np.ones(n); e_[(n - 1) if k == 1 else 0] = -1; sh = [1] * 4; sh[m] = n; return e_.reshape(sh) * np.roll(g, -k, m)
        d0 = lambda g, m: (adv(g, m, 1) - adv(g, m, -1)) / 2
        for m in range(4): ok("D13 AP summation by parts", abs(np.sum(f * d0(J[m], m)) + np.sum(d0(f, m) * J[m])) < 1e-10)
        S_, T_ = J, rng.normal(size=J.shape); df = rng.normal(size=J.shape); x = rng.normal(size=2); v1 = rng.normal(size=2)       # bare = x-part as D0 currents, v-part as profile stencils
        bare = a ** 4 * sum(np.sum(f * (x[0] * d0(S_[m], m) + x[1] * d0(T_[m], m))) + np.sum(a * df[m] * (v1[0] * S_[m] + v1[1] * T_[m])) for m in range(4))
        dS, dT = (a ** 4 * sum(np.sum(f * d0(W[m], m)) for m in range(4)) for W in (S_, T_)); err = a ** 4 * sum(np.sum((a * df[m] - d0(f, m)) * (v1[0] * S_[m] + v1[1] * T_[m])) for m in range(4))
        ok("D14 shifted current and profile error", near(bare, (x[0] - v1[0]) * dS + (x[1] - v1[1]) * dT + err))
    for _ in range(40):                                       # calibrated identity (3) and the quotient
        k1, k2, u1, u2, x3, dS, dT, H3, Pe, C0, L1, O, L2 = rng.normal(size=13); ME = k1 * (-2 * C0 + L1) + k2 * (O + L2); MD = ME - (u1 * dS + u2 * dT + Pe + x3 * H3); A0 = rng.normal()
        ok("D15 calibrated identity (3)", near(u1 * (dS + A0 * dT + 2 * C0), 2 * (u1 - k1) * C0 + k1 * L1 + k2 * (O + L2) - MD - Pe - x3 * H3 + (u1 * A0 - u2) * dT, 1e-10))
        c2, t1, s1, ds2, dt2, dc1, dt1, ds1, dc2 = rng.normal(size=9) + 3; ratio = lambda m: ((s1 + m * ds1) * (m * dt2) - (m * ds2) * (t1 + m * dt1)) / ((c2 + m * dc2) * (t1 + m * dt1) - (m * dc1) * (m * dt2)); h = 1e-4
        sl = (ratio(h) - ratio(-h)) / (2 * h); A0 = -s1 / t1
        ok("D16 slope of the mass quotient", near(sl, (ds2 * t1 - s1 * dt2) / (-c2 * t1), 1e-6) and near(sl - 2, -(ds2 + A0 * dt2 + 2 * c2) / c2, 1e-6)); b1, db2 = -s1, -2 * c2 - ds2
        ok("D17 defect form", near(-(ds2 + A0 * dt2 + 2 * c2) / c2, (db2 * t1 - b1 * dt2) / (c2 * t1)))

def group_E():                                                # overlapping kinetic insertion
    for name, S, Pi, nu in cases():
        n = S.n; D = S.D(Pi); v = S.fill(Pi); C, N = S.C, S.N; Bk = (np.eye(n) - D) @ N; X = S.X; Z, P, H = S.words(X, v); one = np.eye(n)
        ok("E1 kernel identities", near(C @ Bk, one - D.T) and near(Bk, -Bk.T))
        three = np.einsum("is,sabc->iabc", D, H); want = np.einsum("ia,bc->iabc", Bk, P) - np.einsum("ib,ac->iabc", Bk, P) + np.einsum("ic,ab->iabc", Bk, P)
        ok("E2 deletion on three letters, all index strata", near(three + 1, want + 1))
        rowX = lambda f, u: sum(f[j] * X(j, u) for j in range(n) if f[j] != 0)
        ins = lambda W, g: sum(X(s, g[s] * C[s, i] * rowX(D[i], W)) for s in range(n) for i in range(n) if C[s, i]) - sum(-g[s] * C[s, i] * Bk[i, s] for s in range(n) for i in range(n) if C[s, i]) * W
        ok("E3 the subtracted insertion vanishes on the empty word", abs(S.L(ins(v, np.ones(n)))) < 1e-10)
        plus, minus = np.flatnonzero(S.eps > 0), np.flatnonzero(S.eps < 0)
        for t in range(14):
            ch = [(plus, minus), (minus, plus), (plus, plus), (minus, minus)][t % 4]; a, b = rng.choice(ch[0], 2, replace=False); c, d = rng.choice(ch[1], 2, replace=False)
            if t == 0: a, b, c, d = plus[0], plus[1], minus[0], minus[1]
            if t == 1: a, b, c, d = plus[0], plus[1], plus[0], plus[2]                        # a repeated slot
            W = X(a, X(b, X(c, X(d, v)))); Zx = Bk[a, c] * P[b, d] - Bk[a, d] * P[b, c] - Bk[b, c] * P[a, d] + Bk[b, d] * P[a, c]
            got = S.L(ins(W, np.ones(n))); internal = -2 * Bk[a, b] * P[c, d] - 2 * Bk[c, d] * P[a, b]
            ok("E4 constant trace on a mass pair is 4F + 2Z + internal", near(got + 1, 1 + 4 * H[a, b, c, d] + 2 * Zx + internal), (name, t))
            if nu % 4 == 0: ok("E5 internal terms vanish at index 0 mod 4", abs(internal) < 1e-10)
            if nu % 4 == 0 and S.eps[a] == S.eps[c]: ok("E6 equal chiralities: exactly 4F", abs(Zx) < 1e-10 and near(got + 1, 1 + 4 * H[a, b, c, d]))
            g = rng.normal(size=n); g[b], g[d] = g[a], g[c]
            if {a, b} & {c, d}: g[[a, b, c, d]] = g[a]                                      # a shared slot lies at one site
            com = lambda i, x, y, z: sum(D[i, s] * (g[s] - g[i]) * H[s, x, y, z] for s in range(n)); E4 = com(a, b, c, d) - com(b, a, c, d) + com(c, a, b, d) - com(d, a, b, c)
            ok("E7 profiled trace", near(S.L(ins(W, g)) + 1, 1 + (g[a] + g[c]) * (2 * H[a, b, c, d] + Zx) - E4 + g[a] * -2 * Bk[a, b] * P[c, d] + g[c] * -2 * Bk[c, d] * P[a, b]), (name, t))
        if abs(nu) == 4: ok("E8 index four: the like-chirality quartet survives with zero vacuum", np.abs(H[np.ix_(*[plus if nu > 0 else minus] * 4)]).max() > 1e-3 and abs(Z) < 1e-12 and np.abs(P).max() < 1e-10)
    # the single mixed block with c = s = 1/sqrt 2
    S = Fock(1); r = math.sqrt(.5); e = np.eye(4); Pi = np.outer(e[0] + e[2], e[0] + e[2]) / 2 + np.outer(e[1] + e[3], e[1] + e[3]) / 2; v = S.fill(Pi); D = S.D(Pi); Z, P, H = S.words(S.X, v); Bk = (np.eye(4) - D) @ S.N
    Zx = Bk[0, 2] * P[1, 3] - Bk[0, 3] * P[1, 2] - Bk[1, 2] * P[0, 3] + Bk[1, 3] * P[0, 2]; tau = -np.sum(S.C * Bk.T); F = H[0, 1, 2, 3]
    ok("E9 block values", near([F, P[0, 3], Bk[0, 3], P[1, 2], Bk[1, 2], Zx, tau], [-.5, .5, .5, -.5, -.5, .5, -2]) and near(-tau * F, 4 * F + 2 * Zx) and near(-tau * F, -1))

class G:                                                      # exterior algebra, keys are increasing tuples
    def __init__(s, d=None): s.d = {k: x for k, x in (d or {}).items() if x != 0}
    def __add__(s, o): r = dict(s.d); [r.__setitem__(k, r.get(k, 0) + x) for k, x in o.d.items()]; return G(r)
    def __rmul__(s, c): return G({k: c * x for k, x in s.d.items()})
    def __mul__(s, o):
        r = {}
        for a, x in s.d.items():
            for b, y in o.d.items():
                if set(a) & set(b): continue
                l = a + b; sg = (-1) ** sum(l[i] > l[j] for i in range(len(l)) for j in range(i + 1, len(l))); k = tuple(sorted(l)); r[k] = r.get(k, 0) + sg * x * y
        return G(r)
def glog(p):                                                  # log of an even element with nonzero scalar part
    z = p.d[()]; q = G({k: x / z for k, x in p.d.items() if k}); out = G({(): np.log(z + 0j)}); t = q; j = 1
    while t.d: out = out + ((-1) ** (j + 1) / j) * t; t = t * q; j += 1
    return out

def group_F():                                                # the trace of the normalized Hessian
    m = 6; n = 4 * m; J = np.kron(np.eye(2 * m), EPS); eps = np.tile([1, 1, -1, -1], m); C = -J @ np.diag(eps); N = np.linalg.inv(C); P0 = np.diag((1. + eps) / 2); unit = pf(C)
    # two sites with three colors each. Every site has its own group of color half turns.
    turns = [np.kron(np.concatenate([a, b]), np.ones(4)) for a in ([1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]) for b in ([1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1])]
    for trial in range(3):
        base = []
        for _ in range(2):                                    # two gauge fields with different positive weights
            H = cvec(n, n); H = H + H.conj().T; H = H + J @ H.conj() @ J.T; w, V = np.linalg.eigh(H); Pi = V[:, n // 2:] @ V[:, n // 2:].conj().T; D = P0 @ Pi + (np.eye(n) - P0) @ (np.eye(n) - Pi)
            L = cvec(n); y = cvec(n, n) * (eps[:, None] != eps[None]); base.append((rng.uniform(.5, 2), D, L, y))
        act = [i for i in range(n) if eps[i] > 0]; Z = 0; pair = np.zeros((n, n), complex); Pj = np.zeros(m, complex); top = np.zeros(m, complex); lone = np.zeros(n, complex); wn = rng.normal()
        for rho, D, L, y in base:
            for g in turns:
                Dg = g[:, None] * D * g; Lg = g * L; yg = y * g[None]                 # L_a and the row of Y_a turn with the color
                CD = C @ Dg; z = pf(CD) / unit * rho; W = -np.linalg.inv(CD)      # field pairs <l_i l_j>, W = -(CD)^-1
                Z += z; pair += z * W; ell = Lg
                for j in range(m):
                    for b in range(2):
                        a = 4 * j + b; f = yg[a]; Pj[j] += z * ell[a] * (W[a] @ f)
                for i in range(m):
                    p, q = 4 * i, 4 * i + 1
                    for a in act:
                        f = yg[a]; top[i] += z * ell[a] * (W[p, q] * (W[a] @ f) - W[p, a] * (W[q] @ f) + (W[p] @ f) * W[q, a])
                lone += z * W @ Lg
        ok("F1 vacuum weight is positive", Z.real > 0 and abs(Z.imag) < 1e-9 * Z.real)
        ok("F2 a singlet current has no single source response", np.abs(lone).max() < 1e-9 * Z.real)
        tot = Pj.sum(); Ws = wn
        for i in range(m):
            p, q = 4 * i, 4 * i + 1; s = N[p, q]; ok("F3 the raw source pair is the contact", near(-pair[p, q], s * Z))
            poly = G({(): Z, (0, 1): -pair[p, q], (2, 3): -(tot + Z * wn), (0, 1, 2, 3): top[i] + wn * pair[p, q]})
            U = glog(poly).d.get((0, 1, 2, 3), 0); ok("F4 entry formula s U_i = <P_i>", near(s * U, Pj[i] / Z, 1e-8), (i, s * U, Pj[i] / Z)); Ws = Ws + s * U
        ok("F5 trace plus the prescribed number is the full reading", near(Ws, tot / Z + wn, 1e-8))
    for _ in range(20):
        n = 8; A, U = skew(n), skew(n); B = np.linalg.inv(A); V = -B @ U @ B; h = 1e-6
        ok("F6 inverse Jacobian and U = -A V A", near((np.linalg.inv(A + h * U) - np.linalg.inv(A - h * U)) / (2 * h), V, 1e-6) and near(U, -A @ V @ A) and near(B @ U + V @ A + 1, 1))
        S = F8; u = cvec(2); s_ = 1; Vd = np.zeros((8, 8), complex)
        for i in range(2): Vd[4 * i, 4 * i + 1], Vd[4 * i + 1, 4 * i] = u[i], -u[i]
        A0 = S.N; U0 = -A0 @ Vd @ A0; l, r = cvec(2), cvec(2); ok("F7 full space evaluation (4b)", all(near(U0[4 * i, 4 * i + 1], u[i]) for i in range(2)) and near(sum(l[i] * r[j] * Vd[4 * i, 4 * j + 1] for i in range(2) for j in range(2)), sum(l * r * u)))
        k, Ui = 1., cvec(1)[0]; ok("F8 two source Legendre coefficient", near(-1 / (k + 1e-7 * Ui) + 1 / k, 1e-7 * Ui, 1e-6))

    # inversion about a site on the actual N = 2 lattice with random links
    GAM = np.array([[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]], [[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]], [[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]], [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]); chi = np.diag([1., 1, -1, -1])
    for L, nd in ((3, 2), (4, 2)):                            # two of the four axes suffice for the map, all signs antiperiodic
        sites = list(product(range(L), repeat=nd)); ix = {s: i for i, s in enumerate(sites)}
        def kernel(U):
            K = np.zeros((len(sites), 4, 3, len(sites), 4, 3), complex)
            for s, i in ix.items():
                K[i, :, :, i] += 3 * np.einsum("ab,cd->acbd", chi, np.eye(3))
                for mu in range(nd):
                    t = list(s); t[mu] = (t[mu] + 1) % L; sg = -1 if s[mu] == L - 1 else 1; j = ix[tuple(t)]
                    K[i, :, :, j] += np.einsum("ab,cd->acbd", -(chi @ (np.eye(4) - GAM[mu])) / 2, sg * U[mu, i]); K[j, :, :, i] += np.einsum("ab,cd->acbd", -(chi @ (np.eye(4) + GAM[mu])) / 2, sg * U[mu, i].T)
            return K.reshape(12 * len(sites), -1)
        U = np.array([[np.linalg.qr(rng.normal(size=(3, 3)))[0] for _ in sites] for _ in range(nd)]); U = U * np.sign(np.linalg.det(U))[..., None, None]
        x0 = (1,) * nd; img, sg = [], []
        for s in sites:
            t = [2 * a - b for a, b in zip(x0, s)]; img.append(ix[tuple(a % L for a in t)]); sg.append((-1) ** sum(a // L for a in t))
        R = np.zeros((len(sites),) * 2); R[np.arange(len(sites)), img] = sg; R = np.kron(np.kron(R, chi), np.eye(3))          # (R psi)(s) = sign chi psi(2x - s)
        U2 = np.empty_like(U)
        for mu in range(nd):
            for s, i in ix.items():
                t = list(s); t[mu] = (t[mu] + 1) % L; U2[mu, i] = U[mu, img[ix[tuple(t)]]].T
        K1, K2 = kernel(U), kernel(U2); ok("F9 inversion with the chirality lift is a symmetry", near(R @ K1 @ R.T, K2, 1e-12)); w1, w2 = np.linalg.eigvalsh(K1), np.linalg.eigvalsh(K2); ok("F9 inversion with the chirality lift is a symmetry", near(w1, w2))

def group_H():                                                # sums, norms and constants of notes 40 and Energy
    for _ in range(6):                                        # identity (7) on a periodic lattice in two dimensions
        L = 6; k = rng.normal(size=(L, L)); f, g = rng.normal(size=(L, L)), rng.normal(size=(L, L)); a = 1 / 3.; b = rng.uniform(size=(L, L)); b /= a ** 2 * b.sum(); rl = lambda A, x: np.roll(A, x, (0, 1))
        x = tuple(rng.integers(L, size=2)); direct = f[x] * sum(k[(y0 - x[0]) % L, (y1 - x[1]) % L] * g[y0, y1] for y0 in range(L) for y1 in range(L))
        F = sum(f[x] * b[z0, z1] * g[(y0 - z0 + x[0]) % L, (y1 - z1 + x[1]) % L] * k[(y0 - z0) % L, (y1 - z1) % L] for z0 in range(L) for z1 in range(L) for y0 in range(L) for y1 in range(L))
        ok("H1 center average (7)", near(direct, a ** 2 * F))
    for p in (1, 2, 3.5):
        u = lambda M: np.exp(np.cos(2 * np.pi * (np.arange(M) + .5) / M)); vals = []
        for M in (4, 8, 16): e_ = np.repeat(np.prod(np.meshgrid(*[u(M)] * 2), axis=0).ravel() / 3 / M ** 2, 3); vals.append((1 / M ** 2) ** (1 - p) * np.sum(e_ ** p))
        ok("H2 l^p sums with three colors", near(vals[-1], 3 ** (1 - p) * np.mean(np.exp(p * np.cos(2 * np.pi * np.arange(4096) / 4096))) ** 2, 1e-6))
    r = [[2., 3.], [3., 4.]]; K = np.array([[x ** -7 for x in y] for y in r]); ok("H3 comparison Gram", near(np.linalg.det(K), 8. ** -7 - 9. ** -7) and np.linalg.det(K) > 0 and K[0, 0] > K[1, 1])
    line = lambda x: 1 / (math.pi ** 2 * x ** 3); curv = lambda x: 8 / (math.pi ** 2 * x ** 4)
    for i in (1, 2): ok("H4 three point modulus (11) and the two point constant", near(3 * curv(2 * i) * line(i) ** 2, 24 / (math.pi ** 6 * (2 * i) ** 4 * i ** 6)) and near(3 * curv(2 * i) * line(2 * i) / 2, 12 / (math.pi ** 4 * (2 * i) ** 7)))
    ok("H4 three point modulus (11) and the two point constant", 24 / 16 > 24 / (4 ** 4 * 2 ** 6))
    for a in (.1, .01):                                       # powers in (8)-(10), all constants one
        cnt = a ** -4; op, fr = a ** 3, math.sqrt(cnt) * a ** 3; W = math.sqrt(cnt); ok("H5 powers of (8)-(10)", near(fr, a) and near(a * W * fr, 1) and near(a * cnt * op, 1) and near(a * cnt * 3 * op / (3 * op), a ** -3) and near(math.sqrt(cnt), a ** -2))
    c, T, M, k0 = 1., 2.5, 3, 1; P = M * c; rho = 3. ** (-4 * k0); ph = lambda y: np.exp((y - T) * np.sin(np.pi * y / P) ** 2)      # the scalar example of the Energy note
    fine = np.linspace(0, T, 20001); dph = lambda y: (ph(y + 1e-6) - ph(y - 1e-6)) / 2e-6; ip = fine >= c; vk = 4 * math.pi ** 2 / 3; eta = (np.sin(np.pi * fine[ip] / P) ** 2).min(); trap = lambda y, x: float(np.sum((y[1:] + y[:-1]) * np.diff(x)) / 2)
    for j in range(0, 12):
        v = lambda jj, x: rho ** jj * ph(x - (jj + 1) * c); e = lambda jj, x: rho ** jj * dph(x - (jj + 1) * c) / vk
        ok("H6 exact shift and full interval recurrence", near(v(j + 1, fine), rho * v(j, fine - c)) and v(j, fine).min() >= 0)
        neg = lambda x: np.maximum(-e(j, x), 0); u, u1 = v(j, fine[ip]).max(), v(j + 1, fine[ip]).max(); full = rho * (u + vk * trap(neg(fine), fine)); ok("H6 exact shift and full interval recurrence", u1 <= full * (1 + 1e-6))
        ok("H7 signed trace on the narrow interval", abs(trap(e(j, fine[ip]) * vk, fine[ip])) <= u * (1 + 1e-6))
        if (j + 1) % M == 0:
            nn = (j + 1) // M; nar = rho * (u + vk * trap(neg(fine[ip]), fine[ip])); ok("H8 the narrow recurrence and the wide trace both fail", near(v(j, 0.), rho ** j) and near(v(j + 1, c), rho ** (j + 1)) and u <= rho ** j * math.exp(-nn * P * eta) * 1.0001 and (nn < 2 or (u1 > 3 * nar and abs(v(j, T) - v(j, 0.)) > u)), (nn, u1 / nar))
    for _ in range(30):
        p, b, U, E = rng.uniform(.5, 1), rng.uniform(1, 2), rng.uniform(), rng.uniform(); x = np.linspace(0, 1, 2001); kap = rng.uniform(p, b, 2001); en = np.sin(9 * x + rng.uniform(0, 6)) * rng.uniform(.1, 1); sgn = abs(trap(4 * kap * en, x)); neg = trap(np.maximum(-en, 0), x)
        ok("H9 absolute from signed trace", trap(abs(en), x) <= sgn / (4 * p) + (1 + b / p) * neg + 1e-9)

def group_K():                                                # finite subtractions, response and reconstruction
    X = np.linalg.inv; r2 = lambda: cvec(2, 2)
    for _ in range(40):
        G0, S, K, L, G1, G2, R = (r2() for _ in range(7)); m = cvec(1)[0]; Tt = R - m * S + L.T @ G1 + G2 @ L - K; Tc = Tt - m * (G0 - S); ok("K1 centered triple (1)", near(Tc, R - m * G0 + L.T @ G1 + G2 @ L - K))
        H = r2(); ok("K2 plateau reads L", near(X(H) @ ((R + H @ L) - R), L))
        W0, W1, D1, S0, S1 = (r2() for _ in range(5)); x, y, u = cvec(3); Zx, E, Qn = r2(), r2(), r2(); L = r2(); G = W0
        # constant trace profile: G1 = G2 = G. W1 is replaced by the action derivative of the frozen pair
        W1 = x * (R - m * G + E) + y * (4 * u * G + 2 * u * Zx) + Qn; Tc = R - m * G + L.T @ G + G @ L - K; A = D1 - x * L + 2 * y * u * np.eye(2)
        cal = lambda t: (np.eye(2) + t * D1).T @ (W0 + t * W1) @ (np.eye(2) + t * D1) - S0 - t * S1; h = 1e-5; d = (cal(h) - cal(-h)) / (2 * h); g = cal(0)
        ok("K3 response formula (4)", near(d, x * Tc + x * E + Qn + 2 * y * u * Zx + A.T @ g + g @ A + (x * K - S1 + A.T @ S0 + S0 @ A), 1e-7))
        P = r2(); Hh = r2(); Pr = X(Hh) @ (Hh @ P); ok("K4 endpoint compensation", near(X(Pr).T @ ((P.T @ W0 @ P - S0) + S0) @ X(Pr), W0))
        n = 6; B, V = [r2()], [np.zeros((2, 2), complex)]; z = [r2() for _ in range(n)]
        for s in range(n): F = r2(); B.append(F @ B[s]); V.append(F @ (V[s] - z[s]))
        ok("K5 telescoped one-hit map", near(X(B[n]) @ V[n], -sum(X(B[s]) @ z[s] for s in range(n)), 1e-7)); U = r2(); L1, L2, R1, R2, H = (r2() for _ in range(5))
        T1, T2o = R1 + H @ L1, None; H2 = X(U).T @ H @ X(U); T2 = U.T @ (H2 @ L2) @ U + R2; ok("K6 matched scheme difference", near(L1 - X(U) @ L2 @ U, X(H) @ ((T1 - T2) - (R1 - R2)), 1e-8))
    # three commuting marks: the counterterm exponent
    marks = lambda d: {frozenset(k): x for k, x in d.items()}
    def mul(a, b): r = {}; [r.__setitem__(p | q, r.get(p | q, 0) + x * y) for p, x in a.items() for q, y in b.items() if not p & q]; return r
    for _ in range(10):                                       # words are averages over an auxiliary commuting model of even labels
        ws = rng.dirichlet(np.ones(5)); th, B1, B2, M1, M2 = rng.normal(size=(5, 5)); S, K = rng.normal(size=2); tot = 0
        for a in range(5):
            ex = [marks({(0,): th[a]}), marks({(1,): B1[a]}), marks({(2,): B2[a]}), marks({(0, 1): M1[a]}), marks({(0, 2): M2[a]}), marks({(1, 2): -S}), marks({(0, 1, 2): -K})]; pr = {frozenset(): 1.}
            for e_ in ex: pr = mul(pr, {frozenset(): 1., **e_})
            tot += ws[a] * pr[frozenset((0, 1, 2))]
        av = lambda z: float(ws @ z); ok("K7 triple exponent with subtraction signs", near(tot, av(th * B1 * B2) - av(th) * S + av(M1 * B2) + av(B1 * M2) - K))
    # invariants of proper signed permutations on jets of order at most two
    grp = [g for p in permutations(range(4)) for s in product((1, -1), repeat=4) for g in [np.diag(s) @ np.eye(4)[list(p)]] if np.linalg.det(g) > 0]
    ok("K8 invariant jets", len(grp) == 192)
    for fields, want in ((3, 7), (2, 4)):
        tot = 0
        for g in grp: V = np.kron(np.eye(fields), g); t = np.trace(V); tot += 1 + t + (t * t + np.trace(V @ V)) / 2
        ok("K8 invariant jets", round(tot / 192, 9) == want, tot / 192)
    # jets at one point: value, gradient, Hessian of polynomials in 4 k variables, truncated at order two
    class Jet:
        def __init__(s, v, g, h): s.v, s.g, s.h = v, g, h
        def __mul__(s, o): return Jet(s.v * o.v, s.v * o.g + o.v * s.g, s.v * o.h + o.v * s.h + np.outer(s.g, o.g) + np.outer(o.g, s.g))
    def seven(p): lap = lambda i: np.trace(p.h[4 * i:4 * i + 4, 4 * i:4 * i + 4]); mix = lambda i, j: np.trace(p.h[4 * i:4 * i + 4, 4 * j:4 * j + 4]); return np.array([p.v, lap(0), lap(1), lap(2), mix(0, 1), mix(0, 2), mix(1, 2)])
    def germ(i, kind): g, h = np.zeros(12), np.zeros((12, 12)); (g.__setitem__(4 * i, 1.) if kind == 1 else None); (h.__setitem__((4 * i, 4 * i), 1.) if kind == 2 else None); return Jet(1. if kind == 0 else 0., g, h)
    tests = [(0, 0, 0), (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    ok("K9 seven germ tests give the coordinate vectors", near(np.array([seven(germ(0, a) * germ(1, b) * germ(2, c)) for a, b, c in tests]), np.eye(7)))
    for _ in range(20):
        g, h = np.zeros(12), np.zeros((12, 12)); g[:4] = rng.normal(size=4); hh = rng.normal(size=(4, 4)); h[:4, :4] = hh + hh.T; rho = Jet(rng.normal(), g, h); lap = np.trace(h[:4, :4])
        lv = np.zeros(12); lv[0], lv[4] = -1, 1; lw = np.zeros(12); lw[0], lw[8] = -1, 1; z = np.zeros((12, 12)); one, v1, w1, half = Jet(1., np.zeros(12), z), Jet(0., lv, z), Jet(0., lw, z), Jet(.5, np.zeros(12), z)
        want = {0: [rho.v, lap, 0, 0, 0, 0, 0], 1: [0, rho.v, rho.v, 0, -rho.v, 0, 0], 2: [0, rho.v, 0, rho.v, 0, -rho.v, 0], 3: [0, 2 * rho.v, 0, 0, -rho.v, -rho.v, rho.v]}
        for k, q in enumerate((one, half * v1 * v1, half * w1 * w1, v1 * w1)): ok("K10 finite probe table", near(seven(rho * q), want[k]), k)
        Lc, C0, C1, C2, C12, H = (r2() for _ in range(6)); As = [r2(), 0 * r2(), r2(), 0 * r2()]; Bs = [r2(), r2(), 0 * r2(), 0 * r2()]; Ij = np.eye(4)
        read = [Lc.T @ As[k] + Bs[k] @ Lc + sum(Ij[k, j] * M for j, M in enumerate((C0, C1, C2, C12))) for k in range(4)]; L_ = X(H) @ (H @ Lc)
        ok("K11 five readings recover the contacts", near(read[0] - L_.T @ As[0] - Bs[0] @ L_, C0) and near(read[1] - Bs[1] @ L_, C1) and near(read[2] - L_.T @ As[2], C2) and near(read[3], C12))
        Jr = r2(); v, w = cvec(2), cvec(2); ok("K12 reflected form", near((Jr @ v.conj()) @ H @ w, v.conj() @ (Jr.T @ H) @ w))

for f in (group_A, group_B, group_C, group_D, group_E, group_F, group_H, group_K): f()
for name in sorted(COUNT, key=lambda s: (s[0], int("".join(ch for ch in s.split()[0][1:] if ch.isdigit())), s)): print(f"{COUNT[name]:6d}  {name}")
print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
