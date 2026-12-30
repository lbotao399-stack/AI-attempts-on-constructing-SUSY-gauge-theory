import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fa_common import dense_DW, TT, T3, expm_herm, sites, GAM, I4
from oneloop import Xsym, Xp, Xpp, pstar_plus
L = np.array([4, 4, 4, 2]); Vn = int(L.prod()); th = np.array([0.5, 0.3, 0.2, 0.1])
ps = pstar_plus(th, L)
X = sites(tuple(L)).astype(float)
rng = np.random.default_rng(5)
kA = 2*np.pi*np.array([0, 1, 2, 1])/L; aA = rng.normal(size=4) + 1j*rng.normal(size=4)
kB = (2*np.pi*np.array([1, 2, 0, 1]) - 2*th)/L; bB = rng.normal(size=4) + 1j*rng.normal(size=4)
ep = np.array([1, 1j, 0])/np.sqrt(2); e3 = np.array([0, 0, 1.0]); em = np.array([1, -1j, 0])/np.sqrt(2)
phi = (2*th/L*X).sum(1)
G = np.array([expm_herm(-p*T3) for p in phi])
def state(c, p):
    """untwisted 12V x 4 block: columns = spin basis, colour c, twisted momentum p"""
    out = np.zeros((Vn, 3, 4, 4), complex)
    f = np.exp(1j*X @ p)/np.sqrt(Vn)
    col = np.einsum('nab,b->na', G, c)
    for s in range(4):
        out[:, :, s, s] = f[:, None]*col
    return out.reshape(12*Vn, 4)
def links_for(eps, which):
    out = []
    for mu in range(4):
        xm = X + 0.5*np.eye(4)[mu]
        A3 = np.zeros(Vn); B = np.zeros(Vn, complex)
        if which == 'A': A3 = 2*np.real(np.exp(1j*xm @ kA)*aA[mu])/np.sqrt(Vn)
        if which == 'B': B = np.exp(1j*xm @ kB)*bB[mu]/np.sqrt(Vn)
        Af = eps*(np.sqrt(2)*B.real[:, None, None]*TT[0] + np.sqrt(2)*B.imag[:, None, None]*TT[1] + A3[:, None, None]*TT[2])
        Ap = np.einsum('nab,nbc,ndc->nad', G, Af, np.conj(G))
        U0 = expm_herm(2*th[mu]/L[mu]*T3)
        out.append(np.array([(expm_herm(Ap[x]) @ U0).real for x in range(Vn)]))
    return out
for which in ('A', 'B'):
    eps = 1e-4
    DWp = dense_DW(tuple(L), links_for(eps, which)); DWm = dense_DW(tuple(L), links_for(-eps, which)); DW0 = dense_DW(tuple(L), links_for(0, which))
    D1 = (DWp - DWm)/(2*eps); D2 = (DWp + DWm - 2*DW0)/(2*eps**2)
    si = state(ep, ps)
    print("check X0:", np.abs(si.conj().T @ DW0 @ si - Xsym(ps)).max())
    if which == 'A':
        sm = state(ep, ps + kA)
        pred = np.einsum('m,mab->ab', aA, Xp(ps + kA/2))/np.sqrt(Vn)
        print("A: <m|X1|i> err", np.abs(sm.conj().T @ D1 @ si - pred).max(), " |pred|", np.abs(pred).max())
        sm2 = state(ep, ps - kA)
        pred2 = np.einsum('m,mab->ab', np.conj(aA), Xp(ps - kA/2))/np.sqrt(Vn)
        print("A: <m'|X1|i> (-k) err", np.abs(sm2.conj().T @ D1 @ si - pred2).max())
        # seagull diagonal: (1/(2V)) sum_mu (|a(k)|^2 + |a(-k)|^2) Xpp_mu(p*) ;  A3(x)^2 = sum over k,-k
        predS = sum(2*abs(aA[m])**2*Xpp(ps)[m] for m in range(4))/(2*Vn)
        print("A: <i|X2|i> err", np.abs(si.conj().T @ D2 @ si - predS).max(), "|pred|", np.abs(predS).max())
    else:
        sm = state(e3, ps + kB)
        pred = -np.einsum('m,mab->ab', bB, Xp(ps + kB/2))/np.sqrt(Vn)
        print("B: <m|X1|i> err", np.abs(sm.conj().T @ D1 @ si - pred).max(), " |pred|", np.abs(pred).max())
        predS = sum(abs(bB[m])**2*Xpp(ps)[m] for m in range(4))/(2*Vn)
        print("B: <i|X2|i> err", np.abs(si.conj().T @ D2 @ si - predS).max(), "|pred|", np.abs(predS).max())
