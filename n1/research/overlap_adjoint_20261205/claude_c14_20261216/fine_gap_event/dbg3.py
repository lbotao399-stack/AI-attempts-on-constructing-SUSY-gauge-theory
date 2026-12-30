import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from oneloop import Xsym, Xp, Xpp, G_block
rng = np.random.default_rng(1)
pi_ = np.array([-0.53, 0.15, 0.1, 0.1]); k = np.array([0.7, -0.4, 1.1, 0.3]); pm = pi_ + k
al = rng.normal(size=4) + 1j*rng.normal(size=4)
Xd = np.einsum('m,mab->ab', al, Xp(pi_ + k/2))
Xu = np.einsum('m,mab->ab', np.conj(al), Xp(pi_ + k/2))
S = np.einsum('m,mab->ab', np.abs(al)**2, Xpp(pi_))/2
def ReV(eps):
    X = np.zeros((8, 8), complex)
    X[:4, :4] = Xsym(pi_) + eps**2*S; X[4:, 4:] = Xsym(pm)
    X[4:, :4] = eps*Xd; X[:4, 4:] = eps*Xu
    K = X.conj().T @ X
    e, U = np.linalg.eigh(K)
    V = X @ (U/np.sqrt(e)) @ U.conj().T
    return 0.5*(V + V.conj().T)
r0 = np.linalg.eigvalsh(ReV(0))
w = (1 - np.cos(pi_)).sum() - 1; R = np.sqrt(w*w + (np.sin(pi_)**2).sum()); rs = w/R
for eps in (1e-2, 5e-3):
    ev = np.linalg.eigvalsh(ReV(eps))
    i = np.argsort(np.abs(ev - rs))[:4]
    print("eps", eps, "exact mean shift/eps^2", (ev[i].mean() - rs)/eps**2, "spread", np.ptp(ev[i])/eps**2)
G_, rm = G_block(pi_, pi_, k[None]); g = np.trace(G_, axis1=-2, axis2=-1)
print("formula", np.real(np.conj(al) @ g[0] @ al)/4, " r*", rs, "rm", rm)
h = 1e-4
A0 = ReV(0); A1 = (ReV(h) - ReV(-h))/(2*h); A2 = (ReV(h) + ReV(-h) - 2*A0)/(2*h*h)
P = np.zeros((8, 8)); P[:4, :4] = np.eye(4); Qp = np.eye(8) - P
e0, U0 = np.linalg.eigh(A0)
Rinv = sum(np.outer(U0[:, j], U0[:, j].conj())/(rs - e0[j]) for j in range(8) if abs(e0[j] - rs) > 1e-9)
eff = (A2 + A1 @ Rinv @ A1)[:4, :4]
print("numerical second-order eff tr/4", np.trace(eff).real/4, " A2 part", np.trace(A2[:4,:4]).real/4, " resolvent part", np.trace((A1@Rinv@A1)[:4,:4]).real/4)
# analytic pieces
def f(x): return x**-0.5
X0i = Xsym(pi_); X0m = Xsym(pm)
wi = (1-np.cos(pi_)).sum()-1; Ri = np.sqrt(wi**2+(np.sin(pi_)**2).sum())
wm = (1-np.cos(pm)).sum()-1; Rm = np.sqrt(wm**2+(np.sin(pm)**2).sum())
f1 = -1/(Rm*Ri*(Rm+Ri))
Kd = X0m.conj().T @ Xd + Xu.conj().T @ X0i
Vd = Xd/Ri + f1*X0m @ Kd
print("V1[m,i] numeric vs analytic:", np.abs(((ReV(h)-ReV(-h))/(2*h))[4:, :4]).max())
Vfun = lambda eps: (lambda X: X @ np.linalg.inv(np.real_if_close(0)+__import__('scipy').linalg.sqrtm(X.conj().T@X)))(None)
print("---- piece checks")
dag = lambda A: np.conj(np.swapaxes(A, -1, -2))
XdM = Xp(pi_ + k/2); XuM = XdM.copy()
Ri_, Rm_ = Ri, Rm; Fs = 1/Ri; Fm = 1/Rm
KdM = dag(X0m)[None] @ XdM + dag(XdM) @ X0i
KuM = dag(X0i)[None] @ XuM + dag(XuM) @ X0m
VdM = XdM*Fs + f1*(X0m @ KdM)
WdM = 0.5*(VdM + dag(XdM)*Fm + f1*(KdM @ dag(X0i)))
VuM = XuM*Fm + f1*(X0i @ KuM)
WuM = 0.5*(VuM + dag(XuM)*Fs + f1*(KuM @ dag(X0m)))
A1mi = np.einsum('m,mab->ab', al, WdM)
A1im = np.einsum('m,mab->ab', np.conj(al), WuM)
print("(ReV)1[m,i]:", np.abs(A1[4:, :4] - A1mi).max(), np.abs(A1mi).max())
print("(ReV)1[i,m]:", np.abs(A1[:4, 4:] - A1im).max(), np.abs(A1im).max())
rmv = wm/Rm
print("resolvent analytic", np.trace(A1im @ A1mi).real/(rs - rmv)/4, " numeric", np.trace((A1@Rinv@A1)[:4,:4]).real/4)
# second-order analytic (ReV)2[i,i]
f1s = -1/(2*Ri**3); f2 = (Rm + 2*Ri)/(2*Rm*Ri**3*(Ri + Rm)**2)
K1mi = np.einsum('m,mab->ab', al, KdM); K1im = np.einsum('m,mab->ab', np.conj(al), KuM)
X1mi = Xd; X1im = Xu
X2 = S
K2 = dag(X0i) @ X2 + dag(X2) @ X0i + dag(X1mi) @ X1mi
Kh2 = f1s*K2 + f2*(K1im @ K1mi)
Kh1mi = f1*K1mi
V2 = X2*Fs + X1im @ Kh1mi + X0i @ Kh2
print("(ReV)2 tr/4 analytic", np.trace(0.5*(V2 + dag(V2))).real/4, " numeric", np.trace(A2[:4,:4]).real/4)
# direct numeric check of K^{-1/2} second order block
def Kmh(eps):
    X = np.zeros((8, 8), complex)
    X[:4, :4] = Xsym(pi_) + eps**2*S; X[4:, 4:] = Xsym(pm)
    X[4:, :4] = eps*Xd; X[:4, 4:] = eps*Xu
    K = X.conj().T @ X; e, U = np.linalg.eigh(K); return (U/np.sqrt(e)) @ U.conj().T
Kn2 = (Kmh(h) + Kmh(-h) - 2*Kmh(0))/(2*h*h)
print("K^-1/2 second order block err", np.abs(Kn2[:4,:4] - Kh2).max(), np.abs(Kh2).max())
Kn1 = (Kmh(h) - Kmh(-h))/(2*h)
print("K^-1/2 first order block err", np.abs(Kn1[4:,:4] - Kh1mi).max(), np.abs(Kh1mi).max())
print("---- G_block term by term")
import oneloop as OL
src = open('oneloop.py').read()
fsrc = src[src.index('def G_block'):src.index('def cov')]
fsrc = fsrc.replace("    g = tr2(Wu, Wd)/den[:, None, None]\n", "    g = tr2(Wu, Wd)/den[:, None, None]\n    print('res', np.real(np.conj(al)@g[0]@al)/4)\n")
fsrc = fsrc.replace("    XdY = mm(Xd, Y)\n", "    print('after f1', np.real(np.conj(al)@g[0]@al)/4)\n    XdY = mm(Xd, Y)\n")
fsrc = fsrc.replace("    KdY = mm(Kd, Y)\n", "    print('after f1s', np.real(np.conj(al)@g[0]@al)/4)\n    KdY = mm(Kd, Y)\n")
fsrc = fsrc.replace("    # seagull", "    print('after f2', np.real(np.conj(al)@g[0]@al)/4)\n    # seagull")
ns = dict(OL.__dict__); ns['al'] = al
exec(fsrc, ns)
gg, _ = ns['G_block'](pi_, pi_, k[None])
print('total', np.real(np.conj(al)@gg[0]@al)/4)
# analytic same pieces from matrices
print("matrix pieces: X1 Kh1", np.trace(0.5*(X1im@Kh1mi + dag(X1im@Kh1mi))).real/4,
      " f1s part", np.trace(0.5*(X0i@(f1s*dag(X1mi)@X1mi) + dag(X0i@(f1s*dag(X1mi)@X1mi)))).real/4,
      " f2 part", np.trace(0.5*(X0i@(f2*K1im@K1mi) + dag(X0i@(f2*K1im@K1mi)))).real/4,
      " seagull", np.trace(0.5*(X2*Fs + X0i@(f1s*(dag(X0i)@X2+dag(X2)@X0i)) + dag(X2*Fs + X0i@(f1s*(dag(X0i)@X2+dag(X2)@X0i))))).real/4)
Wt = np.einsum('v,vmab,m->ab', np.conj(al), G_[0], al)
print("W eigen", np.sort(np.linalg.eigvalsh(0.5*(Wt+Wt.conj().T))))
ev = np.linalg.eigvalsh(ReV(5e-3)); i = np.sort(np.argsort(np.abs(ev - rs))[:4])
print("exact  ", np.sort((ev[i] - rs)/25e-6))
