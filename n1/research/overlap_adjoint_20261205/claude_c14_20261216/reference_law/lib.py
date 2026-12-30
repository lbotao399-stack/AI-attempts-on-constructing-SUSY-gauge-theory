# Shared routines for the reference law nu (no other author's code used).
import numpy as np
from scipy import special

def S_direct(t, th, N):
    """S(t,th) = sum_{k=0}^{N-1} exp(-4 t sin^2((pi k + th)/N)),  t:(nt,), th:(nth,) -> (nt,nth)"""
    k = np.arange(N)
    out = np.empty((len(t), len(th)))
    for j, x in enumerate(th):
        s2 = np.sin((np.pi*k + x)/N)**2           # (N,)
        out[:, j] = np.exp(-4*np.outer(t, s2)).sum(1)
    return out

def S_poisson(t, th, N, M=4):
    """Poisson form S = N sum_m ive(|m|N,2t) cos(2 m th); returns S and dS = S(th)-S(0) (accurate)."""
    m = np.arange(1, M+1)
    b = N*special.ive(np.outer(np.ones_like(t), m*N), 2*t[:, None])          # (nt,M)
    b0 = N*special.ive(0, 2*t)
    S0 = b0 + 2*b.sum(1)
    dS = 2*np.einsum('tm,mj->tj', b, np.cos(2*np.outer(m, th)) - 1)              # (nt,nth)
    return S0, dS

def H_tensor(nodes, N, kstar0, shift0, du=0.02, umin=np.log(1e-9), tsw_frac=1/50):
    """H(th) = sum_{k != kstar} log lam_k(th') - sum_{k != 0} log lam_k(0) on the tensor grid nodes^4,
    th' = th + shift0 e_0, kstar = (kstar0,0,0,0), lam_k(th) = sum_mu 4 sin^2((pi k_mu + th_mu)/N).
    Heat-kernel representation H = - int dt/t [ sum_{k!=k*} e^{-t lam_k(th')} - sum_{k!=0} e^{-t lam_k(0)} ]."""
    n = len(nodes)
    th0 = nodes + shift0
    ths = nodes
    umax = np.log(80*N**2/np.pi**2)
    u = np.arange(umin, umax + du/2, du)
    t = np.exp(u)
    w = np.full(len(u), du); w[0] = w[-1] = du/2
    tsw = N**2*tsw_frac
    # nearest-mode factors E_mu = exp(-4 t sin^2((pi kstar_mu + th'_mu)/N))
    c0 = 4*np.sin((np.pi*kstar0 + th0)/N)**2
    cs = 4*np.sin(ths/N)**2
    H = np.zeros((n, n, n, n))
    small = t <= tsw
    # small t: Poisson; integrand = [Prod S(th') - S0^4] - expm1(-t lam_*)
    if small.any():
        ts = t[small]
        S0, dS0 = S_poisson(ts, th0, N)
        _, dSs = S_poisson(ts, ths, N)
        for i in range(len(ts)):
            s0 = S0[i]
            A0 = s0 + dS0[i]; As = s0 + dSs[i]
            # telescoping prod(A) - s0^4
            P = (np.einsum('a,b,c,d->abcd', dS0[i], As, As, As)
                 + s0*np.einsum('b,c,d->bcd', dSs[i], As, As)[None]
                 + s0**2*np.einsum('c,d->cd', dSs[i], As)[None, None]
                 + s0**3*dSs[i][None, None, None, :])
            e0 = np.exp(-ts[i]*c0); es = np.exp(-ts[i]*cs)
            lam_t = ts[i]*(c0[:, None, None, None] + cs[None, :, None, None] + cs[None, None, :, None] + cs[None, None, None, :])
            H -= w[small][i]*(P - np.expm1(-lam_t))
    # large t: direct; integrand = [Prod S - Prod E] - [S(0)^4 - 1]
    big = ~small
    if big.any():
        tb = t[big]
        A0 = S_direct(tb, th0, N); As = S_direct(tb, ths, N); Sz = S_direct(tb, np.array([0.0]), N)[:, 0]
        for i in range(len(tb)):
            E0 = np.exp(-tb[i]*c0); Es = np.exp(-tb[i]*cs)
            D0 = A0[i] - E0; Ds = As[i] - Es
            P = (np.einsum('a,b,c,d->abcd', D0, As[i], As[i], As[i])
                 + np.einsum('a,b,c,d->abcd', E0, Ds, As[i], As[i])
                 + np.einsum('a,b,c,d->abcd', E0, Es, Ds, As[i])
                 + np.einsum('a,b,c,d->abcd', E0, Es, Es, Ds))
            z = Sz[i]
            H -= w[big][i]*(P - (z**4 - 1))
    return H

def cheb_nodes(n, a=0.0, b=np.pi/2):
    k = np.arange(n)
    x = np.cos(np.pi*k/(n-1))[::-1]           # Chebyshev-Lobatto on [-1,1], increasing
    return a + (b - a)*(x + 1)/2

def bary_weights(n):
    w = np.ones(n); w[0] = w[-1] = 0.5
    w *= (-1.0)**np.arange(n)
    return w

def interp_matrix(xn, x):
    """barycentric interpolation matrix (len(x), len(xn)) for Chebyshev-Lobatto nodes xn"""
    w = bary_weights(len(xn))
    d = x[:, None] - xn[None, :]
    exact = np.isclose(d, 0, atol=1e-15)
    d[exact] = 1.0
    r = w[None, :]/d
    r /= r.sum(1, keepdims=True)
    rows = exact.any(1)
    r[rows] = exact[rows].astype(float)
    return r

def tensor_eval(T, xn, P, chunk=20000):
    """evaluate tensor-product interpolant with values T (n,n,n,n) at points P (np,4)"""
    out = np.empty(len(P))
    for s in range(0, len(P), chunk):
        p = P[s:s+chunk]
        W = [interp_matrix(xn, p[:, mu]) for mu in range(4)]
        X = np.einsum('pa,abcd->pbcd', W[0], T, optimize=True)
        X = np.einsum('pb,pbcd->pcd', W[1], X)
        X = np.einsum('pc,pcd->pd', W[2], X)
        out[s:s+chunk] = np.einsum('pd,pd->p', W[3], X)
    return out
