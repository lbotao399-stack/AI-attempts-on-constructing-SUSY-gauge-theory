# Shared definitions (Claude Opus 5.5).  Free overlap, Wilson kernel mass -1, r=1.
# Flat abelian links exp(i theta_mu sigma3/N); adjoint charge q sees 2 q theta_mu/N per link.
# Tree block width c (coarse lattice M^4, N=M c); x = 2/(c+1).
import numpy as np

def Bsq(k, c):
    sh = np.sin(k/2)
    out = np.ones_like(k)
    nz = np.abs(sh) > 1e-300
    out[nz] = (np.sin(c*k[nz]/2)/(c*sh[nz]))**2
    return out

def g_of(w, s2):
    # s/(R+w) = s * g, g = 1/(R+w) (w>0) or (R-w)/s^2 (w<=0)
    R = np.sqrt(w*w + s2)
    with np.errstate(divide='ignore', invalid='ignore'):
        g = np.where(w > 0, 1.0/(R + w), np.where(s2 > 0, (R - w)/s2, 0.0))
    return g

def u_block(kappa, c):
    """kappa: (4,) base fine momentum K+2q theta/N; full alias sum over c^4.  returns u (4,)"""
    m = 2*np.pi*np.arange(c)/c
    ks = [kappa[mu] + m for mu in range(4)]
    K0, K1, K2, K3 = np.meshgrid(*ks, indexing='ij')
    s = np.stack([np.sin(K0), np.sin(K1), np.sin(K2), np.sin(K3)])
    w = (1-np.cos(K0)) + (1-np.cos(K1)) + (1-np.cos(K2)) + (1-np.cos(K3)) - 1.0
    s2 = (s*s).sum(0)
    wt = Bsq(K0, c)*Bsq(K1, c)*Bsq(K2, c)*Bsq(K3, c)
    g = g_of(w, s2)
    return (wt*g*s).reshape(4, -1).sum(1)

def u_block_t(kappa, c):
    """same, but spatial kappa_j = 0 exactly (only temporal aliases survive: B(2 pi m/c)=0, m != 0)"""
    m = 2*np.pi*np.arange(c)/c
    k0 = kappa[0] + m
    s0 = np.sin(k0); w = (1-np.cos(k0)) - 1.0
    g = g_of(w, s0*s0)
    return np.array([(Bsq(k0, c)*g*s0).sum(), 0.0, 0.0, 0.0])

def sigma_of_u(u, x):
    return 1.0/np.sqrt(1.0 + x*x*np.dot(u, u))

def Ablock_diff(u1, u2, x):
    """|| (1+ix g.u1)^{-1} - (1+ix g.u2)^{-1} ||_op for Hermitian Clifford gamma (exact, 4x4)"""
    c1 = 1.0/(1.0 + x*x*np.dot(u1, u1)); c2 = 1.0/(1.0 + x*x*np.dot(u2, u2))
    v = x*(c1*u1 - c2*u2)
    return np.sqrt((c1-c2)**2 + np.dot(v, v))
