# Deterministic constants of the flat comparator (Claude Opus 5.5), per block (q,K), alias space m in {0..c-1}^4:
#   d_m^2 = (R+w)/(2R) (D^*D),  b_m = B(kappa_m) (|b|=1),  L = D + alpha Q^*Q.
#   kap_K := (1+alpha) alpha ||Q L^{-1}||_K^2 = x S_K/(1+x^2|u_K|^2),  S_K = sum_m |b_m|^2/d_m^2   (exact)
#   gam_K := lambda_min(diag(d_m^2) + alpha b b^*)  (secular equation, bisection)
#   kap# = max_K kap_K ,  gam# = min_K gam_K   (over the listed block subsets: kap# >= , gam# <= the printed values)
import time, numpy as np
from common import Bsq, g_of
t00 = time.time()
def block(kappa, c):
    m = 2*np.pi*np.arange(c)/c
    K = np.meshgrid(*[kappa[mu] + m for mu in range(4)], indexing='ij')
    s = np.stack([np.sin(k) for k in K]); w = sum(1 - np.cos(k) for k in K) - 1.0
    s2 = (s*s).sum(0); R = np.sqrt(w*w + s2)
    d2 = ((R + w)/(2*R)).ravel()
    small = d2 < 1e-3                                   # stable form for R+w small (w<0)
    d2s = (s2/(2*R*(R - w))).ravel()
    d2 = np.where(small, d2s, d2)
    b2 = (Bsq(K[0], c)*Bsq(K[1], c)*Bsq(K[2], c)*Bsq(K[3], c)).ravel()
    g = g_of(w, s2)
    u = (b2.reshape(K[0].shape)*g*s).reshape(4, -1).sum(1)
    return d2, b2, u
def gam(d2, b2, alpha):
    o = np.argsort(d2); d2 = d2[o]; b2 = b2[o]
    lo, hi = d2[0], d2[1]
    if b2[0] < 1e-300: return d2[0]
    f = lambda mu: 1.0 + alpha*np.sum(b2/(d2 - mu))
    a, b = lo + 1e-18*max(lo, 1e-300), hi - 1e-15*hi
    for _ in range(80):
        mid = 0.5*(a + b)
        if f(mid) < 0: a = mid
        else: b = mid
    return 0.5*(a + b)
for c, stride, kj in ((3, 4, None), (9, 8, None), (27, None, (0, 16))):
    N = 32*c; x = 2.0/(c+1); alpha = 2.0/(c-1)
    K0s = (2*np.arange(32)+1)*np.pi/N
    ks = list(range(0, 32, stride)) + [1, 31] if stride else list(kj)
    ks = sorted(set(ks))
    if c == 27: K0s = K0s[[0, 15, 31]]
    for th0 in (0.0, np.pi/3):
        kapmax = (0, None); gmin = (9, None)
        for q in ((0, 1) if th0 > 0 else (1,)):
            for a in K0s:
                for k1 in ks:
                    for k2 in ks:
                        for k3 in ks:
                            kap = np.array([a + 2*q*th0/N, 2*np.pi*k1/N, 2*np.pi*k2/N, 2*np.pi*k3/N])
                            d2, b2, u = block(kap, c)
                            kv = x*np.sum(b2/d2)/(1 + x*x*np.dot(u, u))
                            if kv > kapmax[0]: kapmax = (kv, (q, round(a*N/np.pi), k1, k2, k3))
                            if d2.min() < gmin[0]:              # gam_K >= min_m d_m^2 : prune
                                gv = gam(d2, b2, alpha)
                                if gv < gmin[0]: gmin = (gv, (q, round(a*N/np.pi), k1, k2, k3))
        print("c=%d theta0=%.4f: kap# >= %.4f at %s (1/x=%.3f) ; gam# <= %.4e at %s (c^2 gam=%.3f)  [%.0fs]" % (
            c, th0, kapmax[0], kapmax[1], 1/x, gmin[0], gmin[1], c*c*gmin[0], time.time() - t00), flush=True)
