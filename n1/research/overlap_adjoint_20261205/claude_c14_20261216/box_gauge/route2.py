# Route 2 (averaged current): Jbar_e = sum_k p_k J_k, J_k = E_{c|k} j(l_e^c); Gram M_kk' = <J_k, G J_k'> on the torus Z_N^4 (zero mode dropped; closed currents).
import numpy as np, sys, functools
print = functools.partial(print, flush=True)
sys.path.insert(0, '.')
from hier import hpath, loop_current, V1, gl_log, G3, G0

KMAX = int(sys.argv[1]); N = int(sys.argv[2])
S = 2**(KMAX+1); off = 2**KMAX - 1          # local frame: relative coordinate r (to x) -> index r + off, r in [-(2^K-1), 2^K]
def Jk(k, mu=0):
    J = np.zeros((4,)+(S+1,)*4); n = 0
    zs = [(2**(k-1)-1, a, b, c) for a in range(2**k) for b in range(2**k) for c in range(2**k)]
    for z in zs:
        cur, _ = loop_current(z, k, mu)
        z = np.array(z)
        for (b, a), s in cur.items():
            idx = tuple(np.array(b) - z + off)          # base point relative to x (= corner + z)
            J[(a,)+idx] += s
        n += 1
    J /= n
    # closedness check: divergence sum_a (J_a(p) - J_a(p - e_a)) = 0
    div = np.zeros((S+1,)*4)
    for a in range(4):
        div += J[a]; div -= np.roll(J[a], 1, axis=a)
    return J, np.abs(div).max(), n

def torus_hat(J):
    out = []
    for a in range(4):
        X = np.zeros((N,)*4); X[:S+1, :S+1, :S+1, :S+1] = J[a]
        out.append(np.fft.rfftn(X)); del X
    return out

q = 2*np.pi*np.arange(N)/N; s2 = 4*np.sin(q/2)**2; s2r = s2[:N//2+1]
qh = s2[:, None, None, None]+s2[None, :, None, None]+s2[None, None, :, None]+s2r[None, None, None, :]
qh[0, 0, 0, 0] = np.inf
wr = np.full(N//2+1, 2.0); wr[0] = 1.0
if N % 2 == 0: wr[-1] = 1.0
W = wr[None, None, None, :]/qh/N**4; del qh

Js = {}
for k in range(1, KMAX+1):
    J, dv, n = Jk(k); Js[k] = J
    print('k=%d: %d loops averaged, max|div J_k| = %.1e, sum|J_k| = %.3f' % (k, n, dv, np.abs(J).sum()))
M = np.zeros((KMAX, KMAX))
for a in range(4):
    F = {}
    for k in range(1, KMAX+1):
        X = np.zeros((N,)*4); X[:S+1, :S+1, :S+1, :S+1] = Js[k][a]; F[k] = np.fft.rfftn(X); del X
    for k in range(1, KMAX+1):
        for kk in range(k, KMAX+1):
            v = np.sum(W*(F[k]*np.conj(F[kk])).real)
            M[k-1, kk-1] += v
            if kk != k: M[kk-1, k-1] += v
    del F
print('N=%d Gram M_kk\' = <J_k, G J_k\'> (k = 1..%d):' % (N, KMAX)); print(np.array2string(M, precision=5))
print('E_k = M_kk: %s;  E_k^{1/2}: %s' % (np.round(np.diag(M), 5), np.round(np.sqrt(np.diag(M)), 5)))
for K in range(1, KMAX):
    p = np.array([2.0**-k for k in range(1, K+1)] + [2.0**-K]); p = np.concatenate([p, np.zeros(KMAX-K-1)])
    print('K=%d (levels 1..%d, top level %d with weight 2^-%d): <Jbar,G Jbar> = %.5f (/G(0) = %.4f); Minkowski sum p_k E_k^1/2 squared = %.5f'
          % (K, K, K+1, K, p@M@p, p@M@p/G0, (p@np.sqrt(np.diag(M)))**2))
p = np.array([2.0**-k for k in range(1, KMAX+1)])
print('idealised infinite hierarchy, levels 1..%d part: <J,GJ> = %.5f, norm = %.5f; residual weight 2^-%d' % (KMAX, p@M@p, np.sqrt(p@M@p), KMAX))
