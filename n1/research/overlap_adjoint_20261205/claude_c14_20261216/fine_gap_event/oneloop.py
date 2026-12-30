# One-loop (second-order) shift of the lowest charged quartet of D^*D about a flat abelian background (Claude Opus 5.5).
# Twisted frame: links exp(i A_mu(x).T) (adjoint), background absorbed into momenta; colours e_+ (charge +1), e_3, e_-.
# Gauge field A_mu(x) = V^{-1/2} sum_k e^{ik(x+mu/2)} a_mu(k);  E[a_mu(k) a_nu(k)^*] = C_{mu nu}(k)
#   C = (4/lam) [ delta/khat^2 - (1-xi) khat khat/khat^4 ],  khat_mu = 2 sin(k_mu/2)   (xi=1 Feynman, xi=0 Landau).
# Channels for the state i=(e_+, p*):  A3 (neutral, k periodic, k != 0 [toron excluded]) -> (e_+, p*+k);
#                                      B = (A1+iA2)/sqrt2 (charge -1, k in (2 pi Z - 2 theta)/L) -> (e_3, p*+k).
# Re V = (V+V^+)/2, V = X (X^+X)^{-1/2}; Daleckii-Krein for (.)^{-1/2}; effective operator on the quartet; v = (1+Re V)/2.
import numpy as np
from fa_common import GAM, I4, wsR

def Xsym(p):
    """X(p) = w + i gamma.s  for p (...,4) -> (...,4,4)"""
    w = (1 - np.cos(p)).sum(-1) - 1.0
    s = np.sin(p)
    return w[..., None, None]*I4 + 1j*np.einsum('...m,mab->...ab', s, GAM)

def Xp(m):
    """X'_mu(m) = sin m_mu + i gamma_mu cos m_mu ;  m (...,4) -> (...,4[mu],4,4)"""
    return np.sin(m)[..., None, None]*I4 + 1j*np.cos(m)[..., None, None]*GAM

def Xpp(m):
    """X''_mu(m) = cos m_mu - i gamma_mu sin m_mu"""
    return np.cos(m)[..., None, None]*I4 - 1j*np.sin(m)[..., None, None]*GAM

def dag(A): return np.conj(np.swapaxes(A, -1, -2))
def mm(A, B): return np.matmul(A, B)

def G_block(p_i, p_f, k):
    """Per intermediate p_m = p_i + k (literal), down field k, up field p_f - p_m (literal):
    G[n,nu,mu] (4x4 spin) = coefficient of beta_nu alpha_mu / V in the second-order effective Re V, E_{f i}.
    returns G (n,4,4,4,4), r_m (n,)"""
    p_i = np.asarray(p_i, float); p_f = np.asarray(p_f, float)
    pm = p_i[None] + k
    wi, s2i, Ri = wsR(p_i); rs = wi/Ri
    wm, s2m, Rm = wsR(pm); rm = wm/Rm
    Fs = 1/Ri; Fm = 1/Rm
    f1 = -1/(Rm*Ri*(Rm + Ri)); f1s = -1/(2*Ri**3); f2 = (Rm + 2*Ri)/(2*Rm*Ri**3*(Ri + Rm)**2)
    X0i = Xsym(p_i); X0f = Xsym(p_f); X0m_ = Xsym(pm)[:, None]
    Xd = Xp(p_i[None] + k/2)                     # (n,4,4,4)
    Xu = Xp((pm + p_f[None])/2)
    Xpp_fi = Xpp((p_i + p_f)/2)                  # (4,4,4)
    Kd = mm(dag(X0m_), Xd) + mm(dag(Xd), X0i)
    Ku = mm(dag(X0f), Xu) + mm(dag(Xu), X0m_)
    f1_ = f1[:, None, None, None]; Fm_ = Fm[:, None, None, None]
    Wd = 0.5*(Xd*Fs + f1_*mm(X0m_, Kd) + dag(Xd)*Fm_ + f1_*mm(Kd, dag(X0i)))
    Wu = 0.5*(Xu*Fm_ + f1_*mm(X0f, Ku) + dag(Xu)*Fs + f1_*mm(Ku, dag(X0m_)))
    den = (rs - rm)
    G = mm(Wu[:, :, None], Wd[:, None, :])/den[:, None, None, None, None]
    G += 0.5*f1_[:, :, None]*(mm(Xu[:, :, None], Kd[:, None, :]) + mm(Ku[:, :, None], dag(Xd)[:, None, :]))
    Q = f1s*mm(dag(Xu)[:, :, None], Xd[:, None, :]) + f2[:, None, None, None, None]*mm(Ku[:, :, None], Kd[:, None, :])
    for m in range(4):
        Q[:, m, m] += f1s*0.5*(dag(X0f) @ Xpp_fi[m] + dag(Xpp_fi[m]) @ X0i)
        G[:, m, m] += 0.25*Fs*(Xpp_fi[m] + dag(Xpp_fi[m]))
    G += 0.5*(mm(X0f, Q) + mm(Q, dag(X0i)))
    return G, rm

def cov(k, lam=1.0, xi=1.0):
    kh = 2*np.sin(k/2); k2 = (kh*kh).sum(-1)
    C = np.eye(4)[None]/k2[:, None, None] - (1 - xi)*kh[:, :, None]*kh[:, None, :]/(k2**2)[:, None, None]
    return 4.0/lam*C

def pstar_plus(theta, L):
    L = np.asarray(L, float); th = np.asarray(theta, float)
    m0 = np.round((-th[0]*2/np.pi - 1)/2)           # minimise |(2m+1)pi + 2 th0|
    cand0 = [((2*m + 1)*np.pi + 2*th[0]) for m in (m0 - 1, m0, m0 + 1)]
    p0 = min(cand0, key=abs)
    ps = [min([2*np.pi*m + 2*th[j] for m in (-1, 0, 1)], key=abs) for j in (1, 2, 3)]
    return np.array([p0] + ps)/L

def kgrid(L, theta, channel):
    """literal k vectors (reps in [-pi,pi)) for channel A3 (periodic, no k=0) or B (charge -1 twisted)"""
    L = np.asarray(L); th = np.asarray(theta, float)
    axes = []
    for mu in range(4):
        n = np.arange(L[mu])
        k = 2*np.pi*n/L[mu] - (2*th[mu]/L[mu] if channel == 'B' else 0.0)
        k = np.mod(k + np.pi, 2*np.pi) - np.pi
        axes.append(k)
    K = np.stack(np.meshgrid(*axes, indexing='ij'), -1).reshape(-1, 4)
    if channel == 'A3':
        K = K[np.abs(K).sum(1) > 0]
    return K
