# S2: exact static abelian model (Claude Opus 5.5).  Fine N^4, N=32c, links: spatial = 1,
# temporal U_0(x) = exp(i (theta0 + phi(x_1)) sigma3 / N)  (phi depends on x_1 only; charge q=+1 sees 2(theta0+phi)/N).
# Exact (no perturbation theory): translation invariance in x_0,x_2,x_3 -> chains in x_1 (4N dim).
# Coarse block (K_0 lowest for q=+1, K_2=K_3=0): only temporal aliases m_0 survive (B(2 pi m/c)=0 spatially).
# Q: tree transport with temporal leg at the root x_1=cX_1:  (Q_m psi)(X_1) = c^{-1/2} B0(k0_m + a(cX_1)) sum_{r<c} psi(cX_1+r).
# usage: python3 s2_static.py c   (c=3: both t0; c=9: t0=pi/8 only, run time)
# A_blk = (1 + i x Y_blk)^{-1},  Y_blk = sum_m Q_m Im(D_m^{-1}) Q_m^*,  D = (1+g5 sgn(g5 D_W))/2.
import sys, time, numpy as np
np.seterr(all="ignore")   # Accelerate matmul emits spurious FP warnings; results checked for finiteness below
t00 = time.time()
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2); Z2 = np.zeros((2, 2))
def chiral(s): return np.block([[Z2, -1j*s], [1j*s, Z2]])
G = [np.block([[Z2, I2], [I2, Z2]]).astype(complex), chiral(s1), chiral(s2), chiral(s3)]
G5 = G[0] @ G[1] @ G[2] @ G[3]
assert np.allclose(G5 @ G5, np.eye(4)) and all(np.allclose(g @ g, np.eye(4)) for g in G)

def chain_Dinv(k0loc, N):
    """k0loc: (N,) local temporal momentum.  returns D^{-1} (4N x 4N), index = 4*x1 + spin"""
    n = 4*N
    DW = np.zeros((n, n), complex)
    for x in range(N):
        blk = 1j*np.sin(k0loc[x])*G[0] + (1 - np.cos(k0loc[x]))*np.eye(4)
        DW[4*x:4*x+4, 4*x:4*x+4] += blk
        xp = (x + 1) % N; xm = (x - 1) % N
        DW[4*x:4*x+4, 4*xp:4*xp+4] += -0.5*(np.eye(4) - G[1])
        DW[4*x:4*x+4, 4*xm:4*xm+4] += -0.5*(np.eye(4) + G[1])
    g5 = np.kron(np.eye(N), G5)
    H = g5 @ DW
    H = 0.5*(H + H.conj().T)
    e, V = np.linalg.eigh(H)
    sg = (V*np.sign(e)) @ V.conj().T
    D = 0.5*(np.eye(n) + g5 @ sg)
    return np.linalg.inv(D), np.abs(e).min()

def A_block(theta0, phi, c):
    N = 32*c; M = 32; x = 2.0/(c+1)
    a = 2*(theta0 + phi)/N
    Y = np.zeros((4*M, 4*M), complex)
    gapmin = 9.0
    for m in range(c):
        k0 = -np.pi/N + 2*np.pi*m/c
        Dinv, gap = chain_Dinv(k0 + a, N); gapmin = min(gapmin, gap)
        ImD = (Dinv - Dinv.conj().T)/(2j)
        # Q_m : (4M x 4N)
        Qm = np.zeros((4*M, 4*N), complex)
        r = np.arange(c)
        for X in range(M):
            kr = k0 + a[c*X]
            B0 = np.exp(1j*kr*r).sum()/c
            for rr in range(c):
                Qm[4*X:4*X+4, 4*(c*X+rr):4*(c*X+rr)+4] = (B0/np.sqrt(c))*np.eye(4)
        Y += Qm @ ImD @ Qm.conj().T
    Y = 0.5*(Y + Y.conj().T)
    A = np.linalg.inv(np.eye(4*M) + 1j*x*Y)
    assert np.all(np.isfinite(A))
    return A, gapmin

def smin(A): return np.linalg.svd(A, compute_uv=False).min()
def opn(A): return np.linalg.svd(A, compute_uv=False).max()

# exactness check against the closed flat formula (u_block_t)
from common import u_block_t, sigma_of_u
CS = [int(a) for a in sys.argv[1:]] or [3]
for c in (3,):
    if 3 not in CS: break
    N = 32*c; th = np.pi/4
    A, gap = A_block(th, np.zeros(N), c)
    sv = np.sort(np.linalg.svd(A, compute_uv=False))
    # flat formula: block (K0=-pi/N, K1 in 2pi k/N, K2=K3=0)
    from common import u_block
    x = 2.0/(c+1)
    fl = np.sort(np.repeat([sigma_of_u(u_block(np.array([-np.pi/N + 2*th/N, 2*np.pi*k/N, 0, 0]), c), x) for k in range(32)], 4))
    print("flat check c=%d theta0=pi/4: max|sv_chain - sv_formula| = %.2e ; min |H| on chains = %.4f" % (c, np.abs(sv - fl).max(), gap))

rng = np.random.default_rng(20261216)
print("\nper sample: s = sd of iid phi(x_1);  b=phi(0) (base point = root), m=mean(phi)")
print("n1=||A-A_flat(t0+b)||  n2=||A-A_flat(t0+m)||  n3=|smin(A)-smin(A_flat(t0+b))|  n4=|smin(A)-smin(A_flat(t0+m))|  (block K0 lowest, K2=K3=0)")
for c in CS:
    N = 32*c
    for th in ((np.pi/8, np.pi/4) if c == 3 else (np.pi/8,)):
        for s in (0.01, 0.05, 0.1, 0.3):
            for rep in range(2 if c == 3 else 1):
                phi = s*rng.standard_normal(N)
                A, _ = A_block(th, phi, c)
                b = phi[0]; m = phi.mean()
                Ab, _ = A_block(th, np.full(N, b), c)
                Am, _ = A_block(th, np.full(N, m), c)
                n1 = opn(A - Ab); n2 = opn(A - Am)
                n3 = abs(smin(A) - smin(Ab)); n4 = abs(smin(A) - smin(Am))
                print("c=%d t0=%.4f s=%.2f b-m=%+.4f: n1=%.3e n2=%.3e n3=%.3e n4=%.3e smin(A)=%.5e" % (c, th, s, b - m, n1, n2, n3, n4, smin(A)))
            sys.stdout.flush()
print("time %.1f s" % (time.time() - t00))
