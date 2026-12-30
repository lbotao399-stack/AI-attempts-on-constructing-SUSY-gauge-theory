# Shift-averaged hierarchical (dyadic, corner-rooted, monotone) gauge: constants.
# loop l_e^c (level k): corner c_k -> x (hierarchical monotone) -> y = x+e_mu -> c_k (reverse hierarchical); |l| = 2(|x-c_k|_1+1).
# level law: P(k* = k) = 2^-k (k = 1..K), 2^-K (k = K+1, top block side 2^{K+1}); given k <= K: x_mu - c_mu = 2^{k-1}-1, x_nu - c_nu iid U{0..2^k-1}.
import numpy as np, sys, functools, itertools
from scipy.special import ive
print = functools.partial(print, flush=True)
G3 = 0.2527310099; G0 = 0.1549333902

def pmf_sum3(m):
    u = np.ones(m)/m; return np.convolve(np.convolve(u, u), u)   # law of U1+U2+U3, U ~ U{0..m-1}

def S_exact(K, kex=14):
    # S_K = E_c (|x-c|_1+1)^{1/2}; exact law for k <= min(K,kex); Jensen upper bound (E X)^{1/2} above kex; top level: max
    s = 0.0
    for k in range(1, K+1):
        if k <= kex:
            p = pmf_sum3(2**k); vals = 2**(k-1) + np.arange(len(p)); s += 2.0**-k*np.dot(p, np.sqrt(vals))
        else:
            s += 2.0**-k*np.sqrt(2**(k+1)-1.5)
    s += 2.0**-K*np.sqrt(2**K + 3*(2**(K+1)-1))
    return s

def S_jensen(K):
    return sum(2.0**-k*np.sqrt(2**(k+1)-1.5) for k in range(1, K+1)) + 2.0**-K*np.sqrt(2**K+3*(2**(K+1)-1))

def hpath(z, k):
    # edges (base point, axis) of the hierarchical monotone path from 0 to z inside the level-k block
    p = np.zeros(4, int); E = []
    for j in range(k-1, -1, -1):
        for i in range(4):
            if (z[i] >> j) & 1:
                for _ in range(2**j):
                    E.append((p.copy(), i)); p[i] += 1
    assert (p == np.asarray(z)).all()
    return E

def loop_current(z, k, mu=0):
    # list of (base, axis, sign): path(0->z) +, e = (z, mu) +, path(0->z+e_mu) -
    y = np.array(z); y[mu] += 1
    L = [(b, a, 1) for (b, a) in hpath(z, k)] + [(np.array(z), mu, 1)] + [(b, a, -1) for (b, a) in hpath(y, k)]
    acc = {}
    for b, a, s in L:
        key = (tuple(b), a); acc[key] = acc.get(key, 0)+s
    return {kk: v for kk, v in acc.items() if v != 0}, len(L)

def V1(cur, t, wt):
    # <j, G j> = int_0^inf sum_{e,e' parallel} j_e j_e' prod_i e^{-2t} I_{|dx_i|}(2t) dt   (Z^4, exact; tail 0 for closed currents at order t^-2)
    tot = 0.0
    for a in range(4):
        P = np.array([k[0] for k in cur if k[1] == a]); w = np.array([cur[k] for k in cur if k[1] == a], float)
        if len(P) == 0: continue
        D = np.abs(P[:, None, :]-P[None, :, :]).reshape(-1, 4); W = (w[:, None]*w[None, :]).reshape(-1)
        D = np.sort(D, axis=1); U, inv = np.unique(D, axis=0, return_inverse=True); Wu = np.bincount(inv.ravel(), W, minlength=len(U))
        keep = np.abs(Wu) > 0; U = U[keep]; Wu = Wu[keep]
        f = np.zeros(len(t))
        for r in range(0, len(U), 2000):
            B = U[r:r+2000]; f += (Wu[r:r+2000][:, None]*np.prod(ive(B[:, :, None], 2*t[None, None, :]), axis=1)).sum(0)
        tot += np.dot(wt, f)
    return tot

def gl_log(n=160, a=1e-9, T=1e7):
    x, w = np.polynomial.legendre.leggauss(n); s0, s1 = np.log(a), np.log(T)
    s = 0.5*(s1-s0)*x+0.5*(s1+s0); ws = 0.5*(s1-s0)*w; t = np.exp(s); return t, ws*t

mode = sys.argv[1]
if mode == 'S':
    for K in [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 40, 60]:
        s = S_exact(K); sj = S_jensen(K)
        print('K=%2d: S_K = %.6f (Jensen bound %.6f);  Sigma_K <= 4 G3 S_K^2 = %.4f (= %.2f G(0));  E_c|l| <= %.3f' % (K, s, sj, 4*G3*s*s, 4*G3*s*s/G0,
              sum(2.0**-k*2*(2**(k+1)-1.5) for k in range(1, K+1)) + 2.0**-K*2*(2**K+3*(2**(K+1)-1))))
    print('sup_K S_Jensen <= sqrt2/(sqrt2-1) + sup_K sqrt7 2^{-K/2}-type terms; numerically max over K<=60 of S_jensen = %.6f, of S_exact = %.6f' %
          (max(S_jensen(K) for K in range(1, 61)), max(S_exact(K) for K in range(1, 61))))
    print('limit sum_k 2^-k sqrt(2^{k+1}) = sqrt2/(sqrt2-1) = %.6f' % (np.sqrt(2)/(np.sqrt(2)-1)))
if mode == 'V1':
    t, wt = gl_log(int(sys.argv[3]) if len(sys.argv) > 3 else 120)
    # checks: plaquette 0.5, 2x2 square 1.369312
    sq = lambda d: {**{((i, 0, 0, 0), 0): 1 for i in range(d)}, **{((d, i, 0, 0), 1): 1 for i in range(d)}, **{((i, d, 0, 0), 0): -1 for i in range(d)}, **{((0, i, 0, 0), 1): -1 for i in range(d)}}
    print('check V1(1x1) = %.6f (0.5), V1(2x2) = %.6f (1.369312)' % (V1(sq(1), t, wt), V1(sq(2), t, wt)))
    rng = np.random.default_rng(1)
    for k in [int(a) for a in sys.argv[2].split(',')]:
        rat = []; rs = []
        Z = [(2**(k-1)-1,)+tuple(rng.integers(0, 2**k, 3)) for _ in range(6)]
        Z += [(2**(k-1)-1, 0, 0, 0), (2**(k-1)-1, 2**k-1, 2**k-1, 2**k-1)]
        for z in Z:
            cur, n = loop_current(z, k); v = V1(cur, t, wt)
            rat.append(v/(G3*n)); rs.append((z, n, round(v, 4)))
        print('k=%d: V1/(G3|l|) over %d loops: min %.4f max %.4f mean %.4f (Lemma 1.1 bound 2);  (z,|l|,V1): %s' % (k, len(Z), min(rat), max(rat), np.mean(rat), rs))
if mode == 'sk':
    # s_k := E_{c|k} V1(l_e^c)^{1/2} exactly (all 2^{3k} loops), k in argv[2]
    t, wt = gl_log(100)
    for k in [int(a) for a in sys.argv[2].split(',')]:
        vals = []; lens = []
        for a in range(2**k):
            for b in range(2**k):
                for c in range(2**k):
                    cur, n = loop_current((2**(k-1)-1, a, b, c), k); vals.append(V1(cur, t, wt) if cur else 0.0); lens.append(n)
        vals = np.array(vals); lens = np.array(lens)
        print('k=%d: %d loops: s_k = E V1^{1/2} = %.6f;  E V1 = %.5f;  Lemma-1.1/Jensen bound (4 G3 (2^{k+1}-1.5))^{1/2} = %.6f;  max V1/(G3|l|) = %.4f'
              % (k, len(vals), np.mean(np.sqrt(np.maximum(vals, 0))), vals.mean(), np.sqrt(4*G3*(2**(k+1)-1.5)), np.max(vals/(G3*lens))))
if mode == 'sigma':
    # Sigma^{1/2} = sum_k p_k s_k with exact s_k (argv[2] = comma list for k = 1..k0) and Lemma-1.1/Jensen bound above k0; sup over K
    sk = [float(a) for a in sys.argv[2].split(',')]; k0 = len(sk)
    sb = lambda k: np.sqrt(4*G3*(2**(k+1)-1.5))
    best = 0
    for K in range(1, 80):
        s = sum(2.0**-k*(sk[k-1] if k <= k0 else sb(k)) for k in range(1, K+1)) + 2.0**-K*np.sqrt(4*G3*(2**K+3*(2**(K+1)-1)))
        best = max(best, s)
        if K in (1, 2, 3, 4, 6, 10, 20, 40, 79): print('K=%2d: Sigma_K^{1/2} <= %.6f, Sigma_K <= %.5f' % (K, s, s*s))
    print('sup_K Sigma_K <= %.5f  (= %.3f G(0));  v_eff = tau^2 Sigma/(6(1-eta)^2) at tau^2 = 6, eta = 0.01: %.4f' % (best**2, best**2/G0, best**2/0.9801))
if mode == 'r2tail':
    # route 2: ||G^{1/2} Jbar^(K)|| <= ||A_4|| + sum_{k=5}^K 2^-k (4G3(2^{k+1}-1.5))^{1/2} + 2^-K (4G3(2^K+3(2^{K+1}-1)))^{1/2}, K >= 4; exact values for K <= 3 given
    A4 = float(sys.argv[2]); ex = [float(a) for a in sys.argv[3].split(',')]
    best = max(ex)
    for K in range(4, 120):
        b = A4 + sum(2.0**-k*np.sqrt(4*G3*(2**(k+1)-1.5)) for k in range(5, K+1)) + 2.0**-K*np.sqrt(4*G3*(2**K+3*(2**(K+1)-1)))
        best = max(best, b*b)
    print('route 2: sup_K <Jbar,G Jbar> <= %.5f (= %.3f G(0))  [exact K<=3: %s; K>=4: Minkowski with Lemma 1.1 above level 4]' % (best, best/G0, ex))
