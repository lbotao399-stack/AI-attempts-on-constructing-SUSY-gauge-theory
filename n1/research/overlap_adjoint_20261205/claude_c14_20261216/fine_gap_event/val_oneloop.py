# Validation of oneloop.G_block (spin-resolved W_+ and quartet coupling kappa) against the exact dense overlap on L=(4,4,4,2): deterministic few-mode field
# eps * A in the twisted frame, mapped to periodic links; lowest two quartets of D^*D vs the second-order prediction.
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fa_common import dense_overlap, TT, T3, expm_herm, sites, v_of
from oneloop import G_block, pstar_plus

t0 = time.time()
L = np.array([4, 4, 4, 2]); Vn = int(L.prod())
th = np.array([0.5, 0.3, 0.2, 0.1])
ps = pstar_plus(th, L)
v0 = float(v_of(ps))
print("L=%s theta=%s p*=%s v0=%.12f" % (L, th, np.round(ps, 6), v0))
rng = np.random.default_rng(5)
# A3 modes (k, -k pairs), B modes (k in (2 pi n - 2 theta)/L)
nA = [np.array(n) for n in ([1, 0, 0, 0], [0, 1, 2, 1], [3, 1, 0, 1], [1, 3, 1, 0])]
nB = [np.array(n) for n in ([0, 0, 0, 0], [1, 2, 0, 1], [2, 1, 3, 0])]
kA = [2*np.pi*n/L for n in nA]
kB = [(2*np.pi*n - 2*th)/L for n in nB]
kB.append(-2*ps - kB[0])          # partner of mode 0: k + k' = -2 p*  (couples the e_+ and e_- quartets)
# check no other B pair hits k+k' = -2p* (mod 2pi)
for i in range(len(kB)):
    for j in range(len(kB)):
        d = np.mod(kB[i] + kB[j] + 2*ps + np.pi, 2*np.pi) - np.pi
        assert (np.abs(d).max() > 1e-9) or ({i, j} == {0, len(kB) - 1})
aA = [rng.normal(size=4) + 1j*rng.normal(size=4) for _ in kA]
bB = [rng.normal(size=4) + 1j*rng.normal(size=4) for _ in kB]
for k in kB: assert np.abs(np.mod(k*L/(2*np.pi) + th/np.pi + 0.5, 1) - 0.5).max() < 1e-9   # k in (2 pi Z - 2 theta)/L

# prediction: W_+ = sum alpha^H G alpha / V (spin matrix), A3 pair form P = G(k) + G(-k)^{T_mu nu};
# kappa = V^-1 [b'_nu b_mu (-Gk_{nu mu}(k)) + b_nu b'_mu (-Gk_{nu mu}(k'))],  Gk = G_block(p*, -p*, .)
W = np.zeros((4, 4), complex)
for k, a in zip(kA, aA):
    G1, _ = G_block(ps, ps, k[None]); G2, _ = G_block(ps, ps, -k[None])
    P = G1[0] + np.swapaxes(G2[0], 0, 1)
    W += np.einsum('v,vmab,m->ab', np.conj(a), P, a)/Vn
for k, b in zip(kB, bB):
    G1, _ = G_block(ps, ps, k[None])
    W += np.einsum('v,vmab,m->ab', np.conj(b), G1[0], b)/Vn
Gk1, _ = G_block(ps, -ps, kB[0][None]); Gk2, _ = G_block(ps, -ps, kB[-1][None])
kap = -(np.einsum('v,vmab,m->ab', bB[-1], Gk1[0], bB[0]) + np.einsum('v,vmab,m->ab', bB[0], Gk2[0], bB[-1]))/Vn
W = 0.5*(W + W.conj().T)
dl = np.trace(W).real/4; W0 = W - dl*np.eye(4)
sp2 = (np.trace(W0 @ W0).real + np.trace(kap @ kap.conj().T).real)/4
print("W_+ eigenvalues (Re V units): %s" % np.round(np.linalg.eigvalsh(W), 8))
print("predicted (v - v0)/eps^2:  delta/2 = %.8f ;  levels (delta -/+ s')/2 = %.8f %.8f ;  tr kk^+/4 = %.3e"
      % (dl/2, (dl - np.sqrt(sp2))/2, (dl + np.sqrt(sp2))/2, np.trace(kap @ kap.conj().T).real/4))

X = sites(tuple(L)).astype(float)
def field(x, eps):
    """twisted-frame adjoint field matrices A_mu(x).T for positions x (n,4): returns (4,n,3,3)"""
    out = np.zeros((4, len(x), 3, 3), complex)
    for mu in range(4):
        xm = x + 0.5*np.eye(4)[mu]
        A3 = np.zeros(len(x)); B = np.zeros(len(x), complex)
        for k, a in zip(kA, aA):
            ph = np.exp(1j*xm @ k)
            A3 += 2*np.real(ph*a[mu])/np.sqrt(Vn)            # a(k) e^{ikx} + conj
        for k, b in zip(kB, bB):
            B += np.exp(1j*xm @ k)*b[mu]/np.sqrt(Vn)
        A1 = np.sqrt(2)*B.real; A2 = np.sqrt(2)*B.imag
        out[mu] = eps*(A1[:, None, None]*TT[0] + A2[:, None, None]*TT[1] + A3[:, None, None]*TT[2])
    return out
def untwist(x, Af):
    phi = (2*th/L*x).sum(1)
    G = np.array([expm_herm(-p*T3) for p in phi])      # exp(-i phi T3)
    return np.einsum('nab,mnbc,ndc->mnad', G, Af, np.conj(G))
# periodicity check of the untwisted field
for mu in range(4):
    sh = L[mu]*np.eye(4)[mu]
    d = np.abs(untwist(X, field(X, 1.0)) - untwist(X + sh, field(X + sh, 1.0))).max()
    print("   periodicity of untwisted field in direction %d: %.1e" % (mu, d))
res = {}
for eps in (0.0, 0.04, 0.02, 0.01, 0.005):
    Ap = untwist(X, field(X, eps))
    links = []
    for mu in range(4):
        U0 = expm_herm(2*th[mu]/L[mu]*T3)
        links.append(np.array([(expm_herm(Ap[mu][x]) @ U0).real for x in range(Vn)]))
        assert np.abs(np.array([(expm_herm(Ap[mu][x]) @ U0).imag for x in range(Vn)])).max() < 1e-12
    D, _ = dense_overlap(tuple(L), links)
    ev = np.linalg.eigvalsh(0.5*(D + D.conj().T)); del D
    res[eps] = ev[:12]
    print("eps=%.3f lowest 12 v: %s" % (eps, " ".join("%.10f" % e for e in ev[:12])))
for eps in (0.04, 0.02, 0.01, 0.005):
    d = (res[eps][[0, 4]] - v0)/eps**2
    print("eps=%.3f  (v_cluster - v0)/eps^2 for the two lowest quartets: %.8f %.8f ; spread within quartets %.1e"
          % (eps, d[0], d[1], max(np.ptp(res[eps][0:4]), np.ptp(res[eps][4:8]))))
print("[time %.1fs]" % (time.time() - t0))
