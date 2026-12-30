# Shared definitions for the fine-gap event F_a (Claude Opus 5.5).
# Massless thermal adjoint overlap, Wilson kernel mass -1 (r=1), time antiperiodic (index 0), space periodic.
# X(p) = sum_mu (1-cos p_mu) - 1 + i gamma.sin p ;  V = X (X^+X)^{-1/2} ;  D = (1+V)/2 ;  D^*D = Re D = (1+Re V)/2.
# Flat abelian links exp(i theta_mu sigma3/N): adjoint charge q has momenta ((2Z + delta_{mu0}) pi + 2 q theta_mu)/N.
import numpy as np

s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
Z2 = np.zeros((2, 2), complex); I2 = np.eye(2, dtype=complex)
def _blk(a, b, c, d): return np.block([[a, b], [c, d]])
GAM = np.array([_blk(Z2, I2, I2, Z2)] + [_blk(Z2, -1j*s, 1j*s, Z2) for s in (s1, s2, s3)])   # gamma_0 (time), gamma_1..3
G5 = GAM[0] @ GAM[1] @ GAM[2] @ GAM[3]
I4 = np.eye(4, dtype=complex)

def wsR(p):
    """p (...,4) -> w, s2, R"""
    w = (1 - np.cos(p)).sum(-1) - 1.0
    s2 = (np.sin(p)**2).sum(-1)
    return w, s2, np.sqrt(w*w + s2)

def v_of(p):
    """squared singular value of the free overlap symbol, v = (1 + w/R)/2 (stable form for w<0)"""
    w, s2, R = wsR(np.asarray(p, float))
    return np.where(w >= 0, (1 + w/R)/2, s2/(2*R*(R - w)))

def pstar(theta, N):
    """minimal-representative momenta: neutral (pi/N,0,0,0); charged |p*_0| = d(2 th0, pi+2piZ)/N, |p*_j| = d(2 th_j, 2piZ)/N"""
    th = np.asarray(theta, float)
    d0 = np.abs(np.mod(2*th[..., 0], 2*np.pi) - np.pi)
    ds = np.abs(np.mod(2*th[..., 1:] + np.pi, 2*np.pi) - np.pi)
    return np.concatenate([d0[..., None], ds], -1)/np.asarray(N, float)

def Nsig_flat(theta, N):
    """exact N_0 sigma_min(D(flat theta)), N scalar or (N_0..N_3)  (min over colours of v at the minimal representative)"""
    pc = pstar(theta, N)
    N0 = np.atleast_1d(np.asarray(N, float))[0]
    vn = np.sin(np.pi/(2*N0))**2
    return N0*np.sqrt(np.minimum(vn, v_of(pc)))

def Nsig_charged(theta, N):
    return N*np.sqrt(v_of(pstar(theta, N)))

# ---------- dense lattice operator (validation only) ----------
def sites(L):
    idx = np.indices(L).reshape(4, -1).T
    return idx

def dense_DW(L, links):
    """L=(L0,L1,L2,L3); links[mu]: (V,3,3) real orthogonal adjoint matrices U_mu(x) (x in C order of np.indices).
    returns D (12V x 12V), index = (x, colour, spin) -> x*12 + c*4 + s"""
    Vn = int(np.prod(L)); idx = sites(L)
    lin = lambda y: np.ravel_multi_index(tuple(y.T), L)
    n = 12*Vn
    DW = np.zeros((Vn, 12, Vn, 12), complex)
    xs = np.arange(Vn)
    DW[xs, :, xs, :] += 3.0*np.eye(12)
    for mu in range(4):
        e = np.zeros(4, int); e[mu] = 1
        yp = idx + e; wrap_p = yp[:, mu] >= L[mu]; yp[:, mu] %= L[mu]
        Pm = 0.5*(I4 - GAM[mu]); Pp = 0.5*(I4 + GAM[mu])
        jp = lin(yp)
        sgn = np.where((mu == 0) & wrap_p, -1.0, 1.0)
        U = np.asarray(links[mu])
        # -1/2 (1-g) U_mu(x) psi(x+mu)  and  -1/2 (1+g) U_mu(x)^+ psi(x) at site x+mu
        DW[xs, :, jp, :] += -sgn[:, None, None]*np.einsum('xab,st->xasbt', U, Pm).reshape(Vn, 12, 12)
        DW[jp, :, xs, :] += -sgn[:, None, None]*np.einsum('xba,st->xasbt', U, Pp).reshape(Vn, 12, 12)
    return DW.reshape(n, n)

def dense_overlap(L, links):
    """L=(L0,L1,L2,L3); links[mu]: (V,3,3) real orthogonal adjoint matrices U_mu(x) (x in C order of np.indices).
    returns D (12V x 12V), index = (x, colour, spin) -> x*12 + c*4 + s"""
    Vn = int(np.prod(L)); n = 12*Vn
    H = dense_DW(L, links)
    g5d = np.tile(np.diag(G5).real, 3*Vn)                    # gamma5 is diagonal in this basis
    H *= g5d[:, None]
    H = 0.5*(H + H.conj().T)
    e, U = np.linalg.eigh(H); del H
    hmin = np.abs(e).min()
    U *= np.sqrt(np.abs(e) > 0)[None, :]
    S = (U*np.sign(e)) @ U.conj().T; del U
    S *= 0.5*g5d[:, None]
    S[np.arange(n), np.arange(n)] += 0.5
    return S, hmin

T3 = np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]])         # (T^a)_{bc} = -i eps_{abc}
T1 = np.array([[0, 0, 0], [0, 0, -1j], [0, 1j, 0]])
T2 = np.array([[0, 0, 1j], [0, 0, 0], [-1j, 0, 0]])
TT = np.array([T1, T2, T3])

def expm_herm(Hm):
    e, U = np.linalg.eigh(Hm)
    return (U*np.exp(1j*e)) @ U.conj().T

# ---------- Chebyshev tensor interpolation of H_P (copied from reference_law/lib.py, same author) ----------
def bary_weights(n):
    w = np.ones(n); w[0] = w[-1] = 0.5
    w *= (-1.0)**np.arange(n)
    return w

def interp_matrix(xn, x):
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
    out = np.empty(len(P))
    for s in range(0, len(P), chunk):
        p = P[s:s+chunk]
        W = [interp_matrix(xn, p[:, mu]) for mu in range(4)]
        X = np.einsum('pa,abcd->pbcd', W[0], T, optimize=True)
        X = np.einsum('pb,pbcd->pcd', W[1], X)
        X = np.einsum('pc,pcd->pd', W[2], X)
        out[s:s+chunk] = np.einsum('pd,pd->p', W[3], X)
    return out
