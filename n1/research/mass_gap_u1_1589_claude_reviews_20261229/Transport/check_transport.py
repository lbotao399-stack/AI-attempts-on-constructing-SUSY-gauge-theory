#!/usr/bin/env python3
"""Independent numerical checks for the signed transport packet of PR #1589.

Everything is built from the definitions in the notes. No file of the packet is
imported. Needs NumPy. Deterministic (fixed seeds). Prints one line per group.
"""
from __future__ import annotations
import itertools, math, sys
import numpy as np

COUNT = {}
def ok(group, cond, info=""):
    COUNT.setdefault(group, 0)
    if not cond:
        print("FAIL", group, info); sys.exit(1)
    COUNT[group] += 1

TOL = 1e-9

# ---------------------------------------------------------------- A. windows
def band(C):
    w = np.linalg.eigvalsh(C)
    return 1.0 / w[0], w[-1]          # k, u with 1/k <= C <= u

def window_data(rng, n_active, n_all, rows):
    """November (10.18)-(10.19): columns on patches, symmetrized covariance,
    mean from the transposed unsymmetrized columns."""
    Pi = np.zeros(n_all); Pi[:n_active] = 1
    LA = rng.normal(size=(rows, n_all)) * 0.35
    LA[:n_all] += np.eye(n_all) * 1.3
    LP = LA + rng.normal(size=LA.shape) * 0.02
    fA = rng.normal(size=rows); fP = fA + rng.normal(size=rows) * 0.03
    patches = [sorted(set([i]) | set(rng.choice(n_all, size=n_all - 2, replace=False)))
               for i in range(n_all)]
    out = []
    for L, f in ((LA, fA), (LP, fP)):
        Lp = L * Pi
        D = Lp.T @ Lp + np.diag(1 - Pi); j = Lp.T @ f
        V = np.zeros((n_all, n_all))   # V[:,i] = column of the i-th window
        for i, O in enumerate(patches):
            inv = np.linalg.inv(D[np.ix_(O, O)])
            V[O, i] = inv[:, O.index(i)]
        out.append((D, j, V, L * Pi, f))
    return patches, out

def group_A():
    rng = np.random.default_rng(1589)
    done = 0
    for _ in range(400):
        n_act = int(rng.integers(3, 6)); n_all = n_act + int(rng.integers(0, 2))
        patches, ((DA, jA, VA, LA, fA), (DP, jP, VP, LP, fP)) = window_data(rng, n_act, n_all, n_all + 3)
        CA, CP = (VA + VA.T) / 2, (VP + VP.T) / 2
        if min(np.linalg.eigvalsh(CA)[0], np.linalg.eigvalsh(CP)[0]) < 0.02:
            continue
        done += 1
        mA, mP = -VA.T @ jA, -VP.T @ jP
        # bounds of the note
        K = 0.0
        for i, O in enumerate(patches):
            K = max(K, np.abs(VA[:, i]).sum(),
                    np.abs(np.linalg.inv(DP[np.ix_(O, O)])).sum(0).max())
        c = m = 0.0
        cL = 0.0
        Lbd = max(np.abs(LP).sum(1).max(), np.abs(LA).sum(0).max(), np.abs(LP).sum(0).max())
        d = max(np.abs(LP - LA).sum(1).max(), np.abs(LP - LA).sum(0).max())
        for i, O in enumerate(patches):
            eps = np.abs((DP - DA)[np.ix_(O, O)]).sum(0).max()
            dl = np.abs((jP - jA)[O]).max(); S = np.abs(jP[O]).max()
            ci = K * K * eps
            ok("A1 column change <= K^2 eps", np.abs(VA[:, i] - VP[:, i]).sum() <= ci + TOL)
            c += ci ** 2; m += (S * ci + K * dl) ** 2
            ok("A2 row control 2Ld, Lf+dt, Lt",
               eps <= 2 * Lbd * d + TOL
               and dl <= Lbd * np.abs(fP - fA).max() + d * np.abs(fA).max() + TOL
               and S <= Lbd * np.abs(fP).max() + TOL)
        Del = CA - CP; v = mA - mP
        ok("A3 covariance and mean difference", (Del ** 2).sum() <= c + TOL and v @ v <= m + TOL)
        kA, uA = band(CA); kP, uP = band(CP); k, u = max(kA, kP), max(uA, uP)
        QA, QP = np.linalg.inv(CA), np.linalg.inv(CP)
        a = float(rng.uniform(0.2, 6)); n = n_all
        KLs = 0.5 * (np.trace(QP @ CA) + np.trace(QA @ CP) - 2 * n + a * v @ (QA + QP) @ v)
        J = 0.5 * (np.sum((QP - QA) * Del) + a * v @ (QA + QP) @ v)
        ok("A4 joint entropy identity", abs(KLs - J) < 1e-7 * (1 + abs(J)))
        ctrue, mtrue = (Del ** 2).sum(), v @ v
        ok("A5 budget k^2 c/2 + a k m", J <= k * k * ctrue / 2 + a * k * mtrue + TOL)
        # held slice
        t = int(rng.integers(1, n)); T = sorted(rng.choice(n, size=t, replace=False))
        U = np.eye(n)[:, T]; s = rng.normal(size=n); s[T] = 0
        H = {}; mu = {}; r = {}
        for key, Q, mm in (("A", QA, mA), ("P", QP, mP)):
            H[key] = U.T @ Q @ U
            mu[key] = np.linalg.solve(H[key], U.T @ Q @ (mm - s))
            r[key] = s + U @ mu[key] - mm
            ok("A6 residual is Q-orthogonal to free increments", np.abs(U.T @ Q @ r[key]).max() < 1e-7)
            for _x in range(2):
                x = rng.normal(size=t)
                E = (s + U @ x - mm) @ Q @ (s + U @ x - mm)
                E2 = r[key] @ Q @ r[key] + (x - mu[key]) @ H[key] @ (x - mu[key])
                ok("A7 square completion on a slice", abs(E - E2) < 1e-7 * (1 + E))
                y = s + U @ x - mm
                ok("A8 residual <= uk |completion|^2", r[key] @ r[key] <= u * k * (y @ y) + TOL)
        dmu = mu["A"] - mu["P"]
        ok("A9 difference of normal equations",
           np.abs(H["P"] @ dmu - U.T @ ((QP - QA) @ r["A"] + QP @ v)).max() < 1e-7)
        ok("A10 paper forms of both normal equations",
           np.abs(H["P"] @ dmu - U.T @ QP @ (v + Del @ QA @ r["A"])).max() < 1e-7 and
           np.abs(H["A"] @ dmu - U.T @ QA @ (v + Del @ QP @ r["P"])).max() < 1e-7)
        CfA, CfP = np.linalg.inv(H["A"]), np.linalg.inv(H["P"])
        cp = u ** 4 * k ** 4 * ctrue
        mst = 2 * u * u * (k ** 4 * ctrue * (r["A"] @ r["A"]) + k * k * mtrue)
        ok("A11 held covariance and drift", ((CfA - CfP) ** 2).sum() <= cp + TOL and dmu @ dmu <= mst + TOL)
        b = float(rng.uniform(0.1, 1)) * a
        Jb = 0.5 * (np.sum((H["P"] - H["A"]) * (CfA - CfP)) + b * dmu @ (H["A"] + H["P"]) @ dmu)
        Gam = k * k * cp / 2 + b * k * mst
        Gst = 0.5 * k * k * ctrue + b * k / 2 * sum(
            (math.sqrt(mtrue) + math.sqrt(ctrue) * np.linalg.norm(Q @ r[key])) ** 2
            for key, Q in (("A", QA), ("P", QP)))
        ok("A12 held entropy <= Gamma and <= Gamma_*", Jb <= Gam + TOL and Jb <= Gst + TOL)
        lm = abs(0.5 * (np.linalg.slogdet(CfA)[1] - np.linalg.slogdet(CfP)[1]))
        ok("A13 log mass <= Lambda and <= Lambda_*",
           lm <= math.sqrt(u * u * t * k ** 4 * cp) / 2 + TOL and lm <= k * math.sqrt(t * ctrue) / 2 + TOL)
    ok("A0 enough admissible samples", done >= 100, done)

# ------------------------------------------- B. integrals, real and complex
def group_B():
    rng = np.random.default_rng(7)
    x = np.linspace(-30, 30, 120001); h = x[1] - x[0]
    I = lambda f: f.sum() * h
    for _ in range(120):
        HA, HP = np.exp(rng.normal(size=2) * 0.3); mA, mP = rng.normal(size=2) * 0.4
        a = float(rng.uniform(0.6, 3)); b = a * float(rng.uniform(0.15, 1))
        y0 = float(rng.uniform(-4, 4)); beta = a + 1j * y0
        EA, EP = HA * (x - mA) ** 2, HP * (x - mP) ** 2
        nd = lambda H, E, z: np.sqrt(z * H / (2 * math.pi)) * np.exp(-z * E / 2)
        p, q = nd(HA, EA, b), nd(HP, EP, b)
        ok("B1 normalization", abs(I(p) - 1) < 1e-8 and abs(I(q) - 1) < 1e-8)
        Jb = I((p - q) * (np.log(HA / HP) / 2 - b * (EA - EP) / 2))
        l1 = I(np.abs(p - q))
        ok("B2 L1 <= sqrt(J)", l1 <= math.sqrt(Jb) + 1e-7)
        lam_mass = abs(0.5 * math.log(HA / HP))
        lam = (beta - b) / b
        # Work with the damped maps w_s F_s, which stay bounded in the tails.
        tA, tP = -b * EA / 2, -b * EP / 2
        rA = np.exp(np.minimum(0, lam.real * (tA - tP)))     # w_A / max(w_A, w_P)
        rP = np.exp(np.minimum(0, lam.real * (tP - tA)))
        up = np.exp(np.maximum(0, np.minimum(700, lam.real * (tA - tP))))  # w_A / min(w_A, w_P)
        D = (x > rng.uniform(-1, 1)) & (x < rng.uniform(1, 2)) if rng.random() < .5 else np.zeros_like(x, bool)
        M, N = 1.0, float(rng.uniform(0, .3))
        phase = np.exp(1j * rng.uniform(0, 6) * np.sin(x * rng.uniform(.2, 2)))
        dP = phase * M * rP                                   # damped G, |G| = M / max(w)
        add = np.minimum(N * up, M - M * rA)                  # damped size of F - G on D^c
        dA = np.where(D, -phase * M, phase * (M * rA + add))
        ok("B3 hypotheses of the boxed bound",
           np.abs(dA).max() <= M + 1e-9 and np.abs(dP).max() <= M + 1e-9 and (add / up).max() <= N + 1e-9)
        pre = np.sqrt(beta / b)
        osc = lambda t: np.exp(1j * lam.imag * t)
        lhs = abs(pre * I(p * osc(tA) * dA - q * osc(tP) * dP))
        rhs = abs(pre) * (M * ((1 + abs(lam)) * math.sqrt(Jb) + abs(lam) * lam_mass
                               + I(p * D) + I(q * D)) + N)
        ok("B4 boxed bound with phase", lhs <= rhs + 1e-7, (lhs, rhs))
        chk = (x > -3) & (x < 3)
        ok("B4a p_beta = (beta/b)^(1/2) p_b exp(lambda t)",
           np.abs(nd(HA, EA, beta) - pre * p * np.exp(lam * tA))[chk].max() < 1e-9)
        # second-moment comparison at a
        pa, qa = nd(HA, EA, a), nd(HP, EP, a)
        Ja = I((pa - qa) * (np.log(HA / HP) / 2 - a * (EA - EP) / 2))
        F2, G2 = np.cos(x) + .2 * x, np.cos(x) + .2 * x - .1 * np.sin(3 * x)
        F2 = np.where(D, -F2, F2)
        l2 = abs(I(pa * F2 - qa * G2))
        r2 = math.sqrt((Ja / 2 + I(pa * D) + I(qa * D)) * (I(pa * F2 ** 2) + I(qa * G2 ** 2))) \
            + I(np.where(D, 0, 2 * pa * qa / (pa + qa + 1e-300) * np.abs(F2 - G2)))
        ok("B5 second-moment comparison with disagreements", l2 <= r2 + 1e-7)
    # scale witness and correlation witness
    p, q = np.exp(-x * x / 2), np.exp(-(x - 1) ** 2 / 2); z = math.sqrt(2 * math.pi)
    ok("B6 missing sqrt(y) costs a constant", I(np.abs(p - q)) / z >= (1 - math.exp(-.5)) / 2)
    g = np.linspace(-8, 8, 801); X, Y = np.meshgrid(g, g)
    def quad(r): return np.exp(-(X * X - 2 * r * X * Y + Y * Y) / (2 * (1 - r * r)))
    P, Q = quad(.5), quad(-.5); P /= P.sum(); Q /= Q.sum()
    ok("B7 same marginals, different joint law",
       np.abs(P.sum(0) - Q.sum(0)).max() < 1e-12 and P[X * Y > 0].sum() - Q[X * Y > 0].sum() > .3)

# ---------------------------------------------------------------- C. CAR
def fock(n):
    N = 2 ** n; A = []
    for i in range(n):
        a = np.zeros((N, N))
        for s in range(N):
            if s >> i & 1:
                a[s ^ (1 << i), s] = (-1) ** bin(s & ((1 << i) - 1)).count("1")
        A.append(a)
    return A

def group_C():
    rng = np.random.default_rng(28)
    n, plus = 6, 3                       # slots 0..2 plus (filled), 3..5 minus (empty)
    A = fock(n); N = 2 ** n
    X = [A[i].T if i < plus else A[i] for i in range(n)]     # X = a^dagger on plus, a on minus
    D = [x.T for x in X]
    om = np.zeros(N); om[(1 << plus) - 1] = 1                # plus filled, minus empty
    for j in range(n):
        ok("C1 X kills the filled-plus ket and D dies on its bra",
           np.abs(X[j] @ om).max() == 0 and np.abs(om @ D[j]).max() == 0)
    ok("C1 X kills the filled-plus ket and D dies on its bra",
       any(np.abs(D[j] @ om).max() > 0 for j in range(plus)))
    word = lambda rows: __import__("functools").reduce(np.matmul, [sum(r[i] * X[i] for i in range(n)) for r in rows], np.eye(N))
    for _ in range(40):
        m, o = int(rng.integers(0, 4)), int(rng.integers(0, 3))
        I = [rng.normal(size=n) for _ in range(m)]
        j = int(rng.integers(n)); v = rng.normal(size=N)
        lhs = word(I) @ D[j] @ v
        rhs = (-1) ** m * D[j] @ word(I) @ v
        for r in range(m):
            rhs = rhs + (-1) ** (m - 1 - r) * I[r][j] * word(I[:r] + I[r + 1:]) @ v
        ok("C2 incoming sign (-1)^(m-r)", np.abs(lhs - rhs).max() < 1e-9)
        # retained order and the block swap
        qmap = rng.normal(size=(2, n)); O = [0, 1][:o]
        bO = [qmap[t] for t in O]
        ok("C3 block swap (-1)^(m|O|)",
           abs(om @ word(I) @ word(bO) @ v - (-1) ** (m * o) * om @ word(bO) @ word(I) @ v) < 1e-9)
        kv = rng.normal(size=n)
        def var(rows, L):
            return sum((word(rows[:r] + [L(rows[r])] + rows[r + 1:]) for r in range(len(rows))), np.zeros((N, N)))
        L = lambda x: x[j] * kv
        ok("C4 marked mixed generator",
           abs(om @ word(I) @ word(bO) @ D[j] @ word([kv]) @ v
               - om @ var(I, L) @ word(bO) @ v - om @ word(I) @ var(bO, L) @ v) < 1e-8)
        # chiral skew frame generator from ordinary creators and removals
        Ac = np.zeros((n, n))
        for blk in (range(plus), range(plus, n)):
            R = rng.normal(size=(3, 3)); R = R - R.T
            Ac[np.ix_(list(blk), list(blk))] = R
        dG = sum(Ac[p, q] * A[p].T @ A[q] for p in range(n) for q in range(n))
        dG2 = sum(Ac[p, q] * D[p] @ X[q] for p in range(n) for q in range(n))
        ok("C5 frame generator equals D X order on both chiralities", np.abs(dG - dG2).max() < 1e-9)
        Gx = lambda x: x @ Ac
        ok("C6 commuting it past a word varies the rows",
           np.abs(om @ word(I) @ dG @ v - om @ var(I, Gx) @ v) < 1e-8)
        # residual identity for arbitrary tangents
        bd = rng.normal(size=(2, n)); R0 = rng.normal(size=(2, 2)); vd = rng.normal(size=N)
        Eb = bd + qmap @ Ac - R0 @ qmap
        w = vd - dG @ v
        def Db(h):
            return sum((word([qmap[t] if s != i else h[t] for s, t in enumerate(O)]) for i in range(o)), np.zeros((N, N)))
        W, B = word(I), word(bO)
        lhs = om @ W @ B @ vd + om @ W @ Db(bd) @ v
        rhs = om @ var(I, Gx) @ B @ v + om @ W @ Db(R0 @ qmap) @ v + om @ W @ Db(Eb) @ v + om @ W @ B @ w
        ok("C7 retained residual, arbitrary tangents", abs(lhs - rhs) < 1e-8)
        # telescoping of the defects
        c2 = rng.normal(size=(2, 2)); cd = rng.normal(size=(2, 2)); Rm, Rr = R0, rng.normal(size=(2, 2))
        Ec = cd + c2 @ Rm - Rr @ c2
        comp = (cd @ qmap + c2 @ bd) + c2 @ qmap @ Ac - Rr @ c2 @ qmap
        ok("C8 defect of a composition", np.abs(comp - (Ec @ qmap + c2 @ Eb)).max() < 1e-9)
    a = fock(3); vac = np.zeros(8); vac[0] = 1
    v = a[1].T @ a[2].T @ vac; g = a[0].T @ a[1] - a[1].T @ a[0]
    ok("C9 three-slot example is -1 twice",
       vac @ a[0] @ a[2] @ g @ v == -1 and vac @ a[1] @ a[2] @ v == -1)
    # output graph
    from math import factorial
    def expm(M):
        out = np.eye(len(M)); t = np.eye(len(M))
        for r in range(1, 40):
            t = t @ M / r; out = out + t
        return out
    for _ in range(20):
        n = 5; A5 = fock(n); Q, _r = np.linalg.qr(rng.normal(size=(n, n))); H = Q[:, :2] @ Q[:, :2].T
        Cs, Y = ((np.eye(n) - H) @ rng.normal(size=(n, n)) @ H for _ in range(2))
        c = lambda M: sum(M[i, j] * A5[i].T @ A5[j] for i in range(n) for j in range(n))
        cr = lambda x: sum(x[i] * A5[i].T for i in range(n))
        an = lambda x: sum(x[i] * A5[i] for i in range(n))
        vac = np.zeros(2 ** n); vac[0] = 1
        wedge = lambda M: cr(M @ Q[:, 0]) @ cr(M @ Q[:, 1]) @ vac
        p = [cr((np.eye(n) - H)[:, i]) for i in range(n)]; h = [an(H[j]) for j in range(n)]
        ph = sum((Y - Cs)[i, j] * p[i] @ h[j] for i in range(n) for j in range(n))
        ok("C10 no contact for one projection", max(np.abs(p[i] @ h[j] + h[j] @ p[i]).max() for i in range(n) for j in range(n)) < 1e-9)
        ok("C11 graph exponential, order p h and plus sign",
           np.abs(expm(ph) @ wedge(np.eye(n) + Cs) - wedge(np.eye(n) + Y)).max() < 1e-7)
        ok("C11 graph exponential, order p h and plus sign",
           np.abs(expm(-ph) @ wedge(np.eye(n) + Cs) - wedge(np.eye(n) + Y)).max() > 1e-3)

# ------------------------------------------------ D. free overlap at identity
def gammas():
    s = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
    z = np.zeros((2, 2)); g = [np.block([[z, -1j * t], [1j * t, z]]) for t in s]
    g.append(np.block([[z, np.eye(2)], [np.eye(2), z]]).astype(complex))
    return g

def group_D():
    g = gammas(); g5 = g[0] @ g[1] @ g[2] @ g[3]; one = np.eye(4)
    for i in range(4):
        for j in range(4):
            ok("D1 Clifford", np.abs(g[i] @ g[j] + g[j] @ g[i] - 2 * (i == j) * one).max() < 1e-12)
    # charge matrix: C gamma_mu C^-1 = -gamma_mu^T, skew, commuting with g5 up to transpose
    K = None
    for S in itertools.product(range(2), repeat=4):
        c = one
        for i, e in enumerate(S):
            if e: c = c @ g[i]
        if np.abs(c + c.T).max() < 1e-12 and all(np.abs(c @ g[i] + g[i].T @ c).max() < 1e-12 for i in range(4)):
            K = np.linalg.inv(c); break
    ok("D2 charge matrix exists and preserves chirality", K is not None and np.abs(K @ g5.T - g5 @ K).max() < 1e-12)
    C = np.linalg.inv(K)
    for mu in range(4):
        w = C @ g[mu] @ g5
        ok("D3 axial spin matrices are skew", np.abs(w + w.T).max() < 1e-12)
        ok("D4 sum over nu of g A g = 2A", np.abs(sum(g[n] @ g[mu] @ g5 @ g[n] for n in range(4)) - 2 * g[mu] @ g5).max() < 1e-12)
    for n in (4, 6, 8):
        k = (2 * np.arange(n) + 1) * math.pi / n
        ks = np.array(list(itertools.product(k, repeat=4)))
        s = np.sin(ks); w = -1 + (1 - np.cos(ks)).sum(1); s2 = (s ** 2).sum(1); R = np.sqrt(w * w + s2)
        pr = 1 + 2 * sum((1 - np.cos(ks[:, i])) * (1 - np.cos(ks[:, j])) for i in range(4) for j in range(i))
        ok("D5 R^2 = 1 + 2 sum >= 1, R <= 7", np.abs(R * R - pr).max() < 1e-10 and R.min() >= 1 - 1e-12 and R.max() <= 7)
        ok("D6 mean of s^2 is 2 and lambda >= 1/98", abs(s2.mean() - 2) < 1e-12 and ((1 - w / R) / 2).mean() >= 1 / 98)
        lam = ((1 - w / R) / 2).mean()
        slash = np.einsum("ki,iab->kab", s, np.array(g))
        X = (w[:, None, None] * one + 1j * slash)
        D = 0.5 * (one + X / R[:, None, None])
        ok("D7 1-D and D^-1 - 1", np.abs((one - D) - ((1 - w / R)[:, None, None] / 2 * one - 1j * slash / (2 * R)[:, None, None])).max() < 1e-12
           and np.abs(np.linalg.inv(D) - one + 1j * slash / (R + w)[:, None, None]).max() < 1e-8)
        inv = np.linalg.inv(D) - one
        ok("D8 G is O(n)", max(np.linalg.norm(inv[i], 2) for i in range(0, len(ks), 7)) <= n)
        def pos(M, x):                      # kernel e^{ik.(x-y)} at displacement x-y
            return np.tensordot(np.exp(1j * ks @ np.array(x)), M, axes=(0, 0)) / len(ks)
        mu, nu = 2, 1
        A = 0.7 * g[mu] @ g5
        ev = np.zeros(4); ev[nu] = 1
        dn, en = (s[:, nu] ** 2 / (2 * R)).mean(), (s[:, nu] ** 2 / (R + w)).mean()
        bn = (np.cos(ks[:, nu]) * (1 - w / R) / 2).mean()
        ok("D9 nearest-neighbour kernels", np.abs(pos(one - D, -ev) - (bn * one - dn * g[nu])).max() < 1e-10
           and np.abs(pos(inv, ev) - en * g[nu]).max() < 1e-10 and dn > 0 and en > 0)
        Gyx = pos(inv, ev) @ K; Gxy = pos(inv, -ev) @ K
        ok("D10 G^T = -G in position space", np.abs(Gxy.T + Gyx).max() < 1e-10)
        val = pos(one - D, -ev) @ A @ Gxy.T
        off = [(i, j) for i in range(4) for j in range(4) if (g5[i, i] * g5[j, j]).real < 0]
        ref = dn * en * g[nu] @ A @ g[nu] @ K
        ok("D11 formula (C), opposite chirality entries", max(abs(val[i, j] - ref[i, j]) for i, j in off) < 1e-10
           and max(abs(ref[i, j]) for i, j in off) > 1e-4)
        if n == 4:                         # (C1) by an honest sum over all sites y
            tot = np.zeros((4, 4), complex)
            for y in itertools.product(range(n), repeat=4):
                d = -np.array(y)
                tot += pos(one - D, d) @ A @ (pos(inv, d) @ K).T
            ok("D12 formula (C1) = lambda A K / 2 by position sum", np.abs(tot - lam / 2 * A @ K).max() < 1e-9)
        kk = np.einsum("kab,bc,kcd->ad", one - D, A, inv @ K) / len(ks)
        ok("D13 formula (C1) in momentum space", np.abs(-kk - lam / 2 * A @ K).max() < 1e-10)
        ok("D14 same-site reading vanishes, same-site variation does not",
           np.abs(pos(inv, 0 * ev)).max() < 1e-12 and np.abs(pos(one - D, 0 * ev) - lam * one).max() < 1e-12)

# ----------------------------------------------- E. powers, recursion, tests
def group_E():
    from fractions import Fraction as Q
    # powers of a: weight sums used in notes 30 and Field
    ok("E1 powers of a", 1 + Q(3, 2) * 2 == 4 and (Q(4) - 2) / 2 == 1 and (Q(5, 2) - 2) / 2 == Q(1, 4)
       and 1 + (Q(4) - 2) / 2 == 2 and 4 * 2 - 2 * Q(6, 5) == Q(28, 5) and 4 - Q(6, 5) == Q(14, 5)
       and 2 * Q(2, 5) == Q(4, 5))
    ok("E2 one- and two-slot steps are neutral", Q(4) - Q(9, 2) + Q(1, 2) == 0 and 4 - 5 + 1 == 0)
    ok("E3 powers of M in the repair table", 4 - 2 * Q(5, 2) == -1 and 4 - Q(5, 2) == Q(3, 2))
    rng = np.random.default_rng(3)
    for _ in range(300):
        q = rng.uniform(0, 5); u0, v0 = rng.uniform(0, 3, 2); u, v, K = u0, v0, 1.0
        for i in range(12):
            ok("E4 pair recursion", v + u * u <= K * K * (v0 + (i * q + 1) * u0 ** 2) * (1 + 1e-12) + TOL)
            c = 1 + rng.exponential(.3); v, u, K = c * v + q * u * u, c * u, K * c
    # rare gain against powers of y and of M (y ~ log M), on a log-log scale
    prev = None
    for ll in (4.0, 6.0, 8.0, 10.0, 14.0):          # log log y
        ls = 1.5 * ll * ll                          # log S^{3/2}
        gain_y, gain_M = ls - ll, ls - math.exp(ll) # log(S^{3/2}/log y), log(S^{3/2}/y)
        if prev: ok("E5 S^{3/2} beats log y and loses to log M", gain_y > prev[0] and (ll < 6 or gain_M < 0))
        prev = (gain_y, gain_M)
    # squares: |T_fg| energy inequality D^2 <= p J from p H_ij >= F_i G_j
    for _ in range(200):
        n = 5; p = rng.uniform(.1, 2); w, F, G = (rng.uniform(0, 1, n) for _ in range(3))
        H = (np.outer(F, G) + rng.uniform(0, 1, (n, n))) / p
        ok("E6 diagonal sum squared <= p J", (w * np.sqrt(F * G)).sum() ** 2 <= p * w @ H @ w + TOL)

for f in (group_A, group_B, group_C, group_D, group_E):
    f()
for name in sorted(COUNT, key=lambda s: (s[0], int("".join(ch for ch in s.split()[0][1:] if ch.isdigit())), s)):
    print(f"{COUNT[name]:6d}  {name}")
print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
