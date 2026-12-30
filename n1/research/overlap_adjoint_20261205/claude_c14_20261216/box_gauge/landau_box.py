# Free-field box Landau gauge (free/Neumann box, full cell complex), d = 4, one colour component, lambda = 1 units.
# v(e) := Var(a^Landau_e) = <u, G_B u>, u = Pi_B 1_e (Pi_B = projection onto ker d_B^T), G_B = Z^4 Green function restricted to box links.
# bounds: <u, L1^{-1} u> = ((curl^T curl)^+)_{ee}  and  (L1^{-1})_{ee},  L1 = curl^T curl + d d^T (box Hodge Laplacian).
import numpy as np, sys, functools, itertools
from scipy.special import ive
from scipy import sparse
print = functools.partial(print, flush=True)
np.set_printoptions(linewidth=200)

def gl_log(n=200, a=1e-9, T=1e5):
    x, w = np.polynomial.legendre.leggauss(n)
    s0, s1 = np.log(a), np.log(T)
    s = 0.5*(s1-s0)*x + 0.5*(s1+s0); ws = 0.5*(s1-s0)*w
    t = np.exp(s); return t, ws*t

def D1(L):  # (L x L+1) difference matrix
    D = np.zeros((L, L+1)); D[np.arange(L), np.arange(L)] = -1; D[np.arange(L), np.arange(1, L+1)] = 1; return D

def eig1(L):
    D = D1(L); lN, QN = np.linalg.eigh(D.T@D); lD, QD = np.linalg.eigh(D@D.T)
    lN[0] = 0.0
    return D, lN, QN, lD, QD

def apply_axes(mats, X):
    # apply matrix mats[i] along axis i of X
    for i, M in enumerate(mats):
        X = np.moveaxis(np.tensordot(M, X, axes=([1], [i])), 0, i)
    return X

def landau_u(L, e0, xs, E):
    # link e = (x, mu=0), x = (e0, xs[0], xs[1], xs[2]); returns list u[nu] (arrays), d^T u residual
    D, lN, QN, lD, QD = E
    n = L+1
    b = np.zeros((n,)*4); x = (e0,)+tuple(xs); y = (e0+1,)+tuple(xs)
    b[y] += 1; b[x] -= 1                       # d^T 1_e
    bh = apply_axes([QN.T]*4, b)
    lam = lN[:, None, None, None]+lN[None, :, None, None]+lN[None, None, :, None]+lN[None, None, None, :]
    ph = np.zeros_like(bh); m = lam > 1e-12; ph[m] = bh[m]/lam[m]
    phi = apply_axes([QN]*4, ph)
    u = []
    for nu in range(4):
        mats = [np.eye(n)]*4; mats = list(mats); mats[nu] = D
        dphi = apply_axes(mats, phi)
        a = -dphi
        if nu == 0: a[x] += 1.0
        u.append(a)
    # divergence check: d^T u = sum_nu D_nu^T u_nu
    div = sum(apply_axes([D.T if i == nu else np.eye(n) for i in range(4)], u[nu]) for nu in range(4))
    return u, np.abs(div).max()

def L1inv_quad(L, u, E):
    D, lN, QN, lD, QD = E
    s = 0.0
    for nu in range(4):
        Qs = [QD.T if i == nu else QN.T for i in range(4)]
        ls = [lD if i == nu else lN for i in range(4)]
        uh = apply_axes(Qs, u[nu])
        lam = ls[0][:, None, None, None]+ls[1][None, :, None, None]+ls[2][None, None, :, None]+ls[3][None, None, None, :]
        s += np.sum(uh**2/lam)
    return s

def L1inv_diag(L, e0, xs, E):
    D, lN, QN, lD, QD = E
    q = [QD[e0, :]**2] + [QN[x, :]**2 for x in xs]; ls = [lD, lN, lN, lN]
    num = q[0][:, None, None, None]*q[1][None, :, None, None]*q[2][None, None, :, None]*q[3][None, None, None, :]
    lam = ls[0][:, None, None, None]+ls[1][None, :, None, None]+ls[2][None, None, :, None]+ls[3][None, None, None, :]
    return np.sum(num/lam)

def Gquad(L, u, t, wt):
    # <u, G_B u> = int_0^inf sum_nu <u_nu, P_t u_nu> dt, P_t = (x)_i K_t, K_t(i,j) = e^{-2t} I_{|i-j|}(2t); tail (sum u)^2/(16 pi^2 T)
    n = L+1; idx = np.abs(np.arange(n)[:, None]-np.arange(n)[None, :])
    tot = 0.0
    for nu in range(4):
        a = u[nu]; f = np.empty(len(t))
        for k, tk in enumerate(t):
            K = ive(idx, 2*tk)
            mats = [K[:a.shape[i], :a.shape[i]] for i in range(4)]
            f[k] = np.sum(a*apply_axes(mats, a))
        tot += np.dot(wt, f) + a.sum()**2/(16*np.pi**2*t[-1]*np.exp(0))  # tail beyond T (leading)
    return tot

def check_hodge(L):
    # sparse box complex, L1 = curl^T curl + d d^T vs product formula (mu-block = sum_{nu!=mu} N_nu + (DD^T)_mu)
    n = L+1; V = np.arange(n**4).reshape((n,)*4)
    links = []; lid = {}
    for mu in range(4):
        for x in itertools.product(range(n), repeat=4):
            if x[mu] < L: lid[(x, mu)] = len(links); links.append((x, mu))
    d = sparse.lil_matrix((len(links), n**4))
    for i, (x, mu) in enumerate(links):
        y = list(x); y[mu] += 1; d[i, V[tuple(y)]] = 1; d[i, V[x]] = -1
    pl = []
    for mu in range(4):
        for nu in range(mu+1, 4):
            for x in itertools.product(range(n), repeat=4):
                if x[mu] < L and x[nu] < L:
                    xm = list(x); xm[mu] += 1; xn = list(x); xn[nu] += 1
                    pl.append([(lid[(x, mu)], 1), (lid[(tuple(xm), nu)], 1), (lid[(tuple(xn), mu)], -1), (lid[(x, nu)], -1)])
    c = sparse.lil_matrix((len(pl), len(links)))
    for i, p in enumerate(pl):
        for j, s in p: c[i, j] += s
    d = d.tocsr(); c = c.tocsr()
    L1 = (c.T@c + d@d.T).toarray()
    Dm = D1(L); N = Dm.T@Dm; DDt = Dm@Dm.T
    # product formula in the ordering of 'links' (mu blocks, x in lexicographic order with x[mu] < L)
    P = np.zeros_like(L1); off = 0
    for mu in range(4):
        sizes = [L if i == mu else n for i in range(4)]
        blk = np.zeros((np.prod(sizes),)*2)
        for i in range(4):
            mats = [np.eye(s) for s in sizes]; mats[i] = DDt if i == mu else N
            M = mats[0]
            for mm in mats[1:]: M = np.kron(M, mm)
            blk += M
        m = blk.shape[0]; P[off:off+m, off:off+m] = blk; off += m
    # Hodge: harmonic space dim = dim ker L1
    ev = np.linalg.eigvalsh(L1)
    return np.abs(L1-P).max(), ev.min(), len(links), len(pl), (c@d).count_nonzero() if hasattr(c@d, 'count_nonzero') else 0

def classes(L):
    out = []
    for e0 in range((L-1)//2+1):
        for xs in itertools.combinations_with_replacement(range(L//2+1), 3):
            m = 4*(2 if e0 != L-1-e0 else 1)
            for xx in xs: m *= (2 if xx != L-xx else 1)
            m *= len(set(itertools.permutations(xs)))
            out.append((e0, xs, m))
    return out

mode = sys.argv[1]
if mode == 'hodge':
    for L in [2, 3]:
        r = check_hodge(L); print('L=%d: max|L1 - product formula| = %.3g, lambda_min(L1) = %.6f, #links %d, #plaq %d, nnz(curl d) = %d' % ((L,)+r))
if mode == 'g0':
    for nn in [120, 200, 300]:
        t, wt = gl_log(nn)
        print('nodes %d: G(0) = %.10f (tail incl.)' % (nn, np.dot(wt, ive(0, 2*t)**4) + 1/(16*np.pi**2*t[-1])))
if mode == 'scan':
    Ls = [int(a) for a in sys.argv[2].split(',')]; nn = int(sys.argv[3])
    t, wt = gl_log(nn)
    G0 = 0.1549333902
    for L in Ls:
        E = eig1(L); best = None; acc = 0.0; mt = 0; rows = []
        for (e0, xs, m) in classes(L):
            u, dv = landau_u(L, e0, xs, E)
            v = Gquad(L, u, t, wt); b1 = L1inv_quad(L, u, E); b2 = L1inv_diag(L, e0, xs, E)
            rows.append((v, e0, xs, b1, b2, dv)); acc += m*v; mt += m
        rows.sort(key=lambda r: -r[0])
        assert mt == 4*L*(L+1)**3
        v, e0, xs, b1, b2, dv = rows[0]
        cen = min(rows, key=lambda r: abs(r[1]-(L-1)/2)+sum(abs(x-L/2) for x in r[2]))
        print('L=%2d: #classes %d; max_e v = %.6f at e0=%d x=%s (v/G0 = %.4f; bounds <u,L1^-1 u> = %.6f, (L1^-1)_ee = %.6f; max|d^T u| = %.1e)' % (L, len(rows), v, e0, xs, v/G0, b1, b2, dv))
        print('       mean_e v = %.6f (/G0 = %.4f);  central link v = %.6f (/G0 = %.4f), e0=%d x=%s;  max_e (L1^-1)_ee over classes = %.6f;  all v <= <u,L1^-1u> <= (L1^-1)_ee: %s'
              % (acc/mt, acc/mt/G0, cen[0], cen[0]/G0, cen[1], cen[2], max(r[4] for r in rows), all(r[0] <= r[3]*(1+1e-9) and r[3] <= r[4]*(1+1e-9) for r in rows)))
        print('       top 5:', [(round(r[0], 5), r[1], r[2]) for r in rows[:5]])
if mode == 'ubound':
    # U(L) = max_e (L1^{-1})_ee over all links, via 1D eigen sums (product structure); argmax
    Ls = [int(a) for a in sys.argv[2].split(',')]
    for L in Ls:
        E = eig1(L); D, lN, QN, lD, QD = E
        best = (0, None)
        cand_x = sorted(set([0, 1, 2, L//2] if L > 12 else range(L//2+1)))
        cand_e = sorted(set([0, 1, 2, (L-1)//2] if L > 12 else range((L-1)//2+1)))
        # heat-kernel form: (L1^-1)_ee = int_0^inf hD_e0(t) prod_i hN_xi(t) dt (1D eigen sums; no 4D arrays)
        T = 80/lD[0]; tt, ww = gl_log(400, 1e-9, T)
        hN = (QN**2)@np.exp(-np.outer(lN, tt)); hD = (QD**2)@np.exp(-np.outer(lD, tt))
        f = lambda e0, xs: np.dot(ww, hD[e0]*hN[xs[0]]*hN[xs[1]]*hN[xs[2]])
        for e0 in cand_e:
            for xs in itertools.combinations_with_replacement(cand_x, 3):
                v = f(e0, xs)
                if v > best[0]: best = (v, (e0, xs))
        cen = f((L-1)//2, (L//2,)*3)
        if L <= 12: assert abs(cen-L1inv_diag(L, (L-1)//2, (L//2,)*3, E)) < 1e-7*cen
        print('L=%3d: max_e (L1^-1)_ee = %.6f at e0,x = %s;  central (L1^-1)_ee = %.6f' % (L, best[0], best[1], cen))
if mode == 'ulim':
    # L -> infinity corner limit: int_0^inf (p_t(0)+p_t(1))^3 p_t(0) dt, p_t(n) = e^{-2t} I_n(2t); and G(0)
    t, wt = gl_log(300, 1e-9, 1e7)
    p0 = ive(0, 2*t); p1 = ive(1, 2*t)
    print('U_inf = int (p0+p1)^3 p0 dt = %.8f  (tail ~ 8/(4 pi T)^2 * T neglected: %.2e);  G(0) = %.10f' % (np.dot(wt, (p0+p1)**3*p0), 8/(16*np.pi**2*1e7), np.dot(wt, p0**4)+1/(16*np.pi**2*1e7)))
