# Gaussian (one-loop) statistics of the second-order effective operator on the lowest charged level (Claude Opus 5.5).
#   W_+ = sum_modes alpha^H G alpha / V   (4x4 spin matrix, Re V units),  kappa = e_+ <-> e_- quartet coupling.
#   delta = tr W_+/4 ;  levels delta -/+ s',  s'^2 = [tr W0^2 + tr kappa kappa^+]/4   (W0 = traceless part).
# All quantities at lam = 1 (C = 4/khat^2 ...); scale: first moments 1/lam, second moments 1/lam^2.
import numpy as np, itertools
from fa_common import GAM, wsR
from oneloop import G_block, pstar_plus

def khat2(k): return (4*np.sin(k/2)**2).sum(-1)
def Cmat(k, xi):
    kh = 2*np.sin(k/2); k2 = (kh*kh).sum(-1)
    return 4.0*(np.eye(4)[None]/k2[:, None, None] - (1 - xi)*kh[:, :, None]*kh[:, None, :]/(k2**2)[:, None, None])

def traceless(G):
    t = np.trace(G, axis1=-2, axis2=-1)/4
    return G - t[..., None, None]*np.eye(4)

def tr_pair(A, B):
    """sum_{nu mu} tr(A_{nu mu} B_{mu nu}) per n : A,B (n,4,4,4,4)"""
    return np.einsum('nvmab,nmvba->n', A, B)

def spin_intertwiner(R):
    """unitary U with U gamma_nu U^+ = sum_mu R[mu,nu] gamma_mu (R orthogonal 4x4)"""
    Gp = np.einsum('mn,mab->nab', R, GAM)
    mono = []; monop = []
    for r in range(5):
        for c in itertools.combinations(range(4), r):
            A = np.eye(4, dtype=complex); Ap = np.eye(4, dtype=complex)
            for i in c: A = A @ GAM[i]; Ap = Ap @ Gp[i]
            mono.append(A); monop.append(Ap)
    rng = np.random.default_rng(3); M = rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4))
    U = sum(Ap @ M @ A.conj().T for A, Ap in zip(mono, monop))
    U = U/np.sqrt((U @ U.conj().T)[0, 0].real)
    assert np.allclose(U @ U.conj().T, np.eye(4), atol=1e-10)
    for n in range(4): assert np.allclose(U @ GAM[n] @ U.conj().T, Gp[n], atol=1e-10)
    return U

def cubic_group():
    out = []
    for perm in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            R = np.zeros((4, 4)); R[0, 0] = 1
            for j in range(3): R[1 + perm[j], 1 + j] = sg[j]
            out.append(spin_intertwiner(R))
    return out

def reps_sym(N):
    """spatial n sorted 0<=n1<=n2<=n3<=N/2 with orbit sizes under the signed permutation group"""
    h = N//2; R = []; W = []
    for a in range(h + 1):
        for b in range(a, h + 1):
            for c in range(b, h + 1):
                n = (a, b, c)
                nperm = len(set(itertools.permutations(n)))
                nref = 2**sum(1 for x in n if x not in (0, h))
                R.append(n); W.append(nperm*nref)
    return np.array(R), np.array(W, float)

def accumulate(ps, K, wts, V, sc_mask=None, pair=False, xis=(1.0, 0.0)):
    """returns dict: EW[xi] (4x4), cov0 (Feynman cov of tr W0^2), vtr (Feynman Var tr W), min|den|"""
    out = {"EW": {xi: np.zeros((4, 4), complex) for xi in xis}, "cov0": 0.0, "vtr": 0.0, "minden": np.inf}
    rs = wsR(ps)[0]/wsR(ps)[2]
    for s in range(0, len(K), 2500):
        k = K[s:s+2500]; w = wts[s:s+2500]
        G, rm = G_block(ps, ps, k)
        out["minden"] = min(out["minden"], np.abs(rs - rm).min())
        for xi in xis:
            C = Cmat(k, xi)
            out["EW"][xi] += np.einsum('n,nmv,nvmab->ab', w, C, G)/V
        c = 4.0/khat2(k)
        if pair:
            G2, rm2 = G_block(ps, ps, -k)
            out["minden"] = min(out["minden"], np.abs(rs - rm2).min())
            P = G + np.swapaxes(G2, 1, 2)
            sc = sc_mask[s:s+2500]
            ns = ~sc
            if ns.any():
                Pn = P[ns]; P0 = traceless(Pn); pt = np.trace(Pn, axis1=-2, axis2=-1)
                out["cov0"] += 0.5*(w[ns]*c[ns]**2*tr_pair(P0, P0).real).sum()/V**2
                out["vtr"] += 0.5*(w[ns]*c[ns]**2*np.einsum('nvm,nmv->n', pt, pt).real).sum()/V**2
            if sc.any():
                Phi = np.exp(1j*k[sc]/2)
                Gh = np.conj(Phi)[:, :, None, None, None]*Phi[:, None, :, None, None]*G[sc]
                S = 0.5*(Gh + np.swapaxes(Gh, 1, 2)); S0 = traceless(S); st = np.trace(S, axis1=-2, axis2=-1)
                out["cov0"] += 2*(w[sc]*c[sc]**2*np.einsum('nvmab,nvmba->n', S0, S0).real).sum()/V**2
                out["vtr"] += 2*(w[sc]*c[sc]**2*(st*st).sum((1, 2)).real).sum()/V**2
        else:
            G0 = traceless(G); gt = np.trace(G, axis1=-2, axis2=-1)
            out["cov0"] += (w*c**2*tr_pair(G0, G0).real).sum()/V**2
            out["vtr"] += (w*c**2*np.einsum('nvm,nmv->n', gt, gt).real).sum()/V**2
    return out

def kappa2(ps, K, wts, V):
    """E tr(kappa kappa^+) (Feynman): (1/2) sum_k c(k) c(k') sum_{nu mu} ||Gk_{nu mu}(k) + Gk_{mu nu}(k')||_F^2 / V^2"""
    tot = 0.0
    for s in range(0, len(K), 2500):
        k = K[s:s+2500]; w = wts[s:s+2500]; kp = -2*ps[None] - k
        G1, _ = G_block(ps, -ps, k); G2, _ = G_block(ps, -ps, kp)
        H = G1 + np.swapaxes(G2, 1, 2)
        tot += 0.5*(w*(4/khat2(k))*(4/khat2(kp))*(np.abs(H)**2).sum((1, 2, 3, 4))).sum()/V**2
    return tot

def grids_full(L, th):
    L = np.asarray(L); th = np.asarray(th, float)
    def ax(mu, twist):
        n = np.arange(L[mu]); k = (2*np.pi*n - (2*th[mu] if twist else 0.0))/L[mu]
        return np.mod(k + np.pi, 2*np.pi) - np.pi
    KA = np.stack(np.meshgrid(*[ax(m, False) for m in range(4)], indexing='ij'), -1).reshape(-1, 4)
    KA = KA[np.abs(KA).sum(1) > 0]
    scA = np.all(np.isclose(np.mod(2*KA, 2*np.pi), 0) | np.isclose(np.mod(2*KA, 2*np.pi), 2*np.pi), axis=1)
    KB = np.stack(np.meshgrid(*[ax(m, True) for m in range(4)], indexing='ij'), -1).reshape(-1, 4)
    return KA, scA, KB

def grids_sym(N, th0):
    R, Wt = reps_sym(N)
    ks = 2*np.pi*R/N
    n0 = np.arange(N)
    kA0 = np.mod(2*np.pi*n0/N + np.pi, 2*np.pi) - np.pi
    kB0 = np.mod((2*np.pi*n0 - 2*th0)/N + np.pi, 2*np.pi) - np.pi
    KA = np.concatenate([np.repeat(kA0, len(R))[:, None], np.tile(ks, (N, 1))], 1); wA = np.tile(Wt, N)
    keep = np.abs(KA).sum(1) > 0; KA = KA[keep]; wA = wA[keep]
    scA = np.all(np.isclose(np.mod(2*KA, 2*np.pi), 0) | np.isclose(np.mod(2*KA, 2*np.pi), 2*np.pi), axis=1)
    KB = np.concatenate([np.repeat(kB0, len(R))[:, None], np.tile(ks, (N, 1))], 1); wB = np.tile(Wt, N)
    return KA, wA, scA, KB, wB

def quartet_stats(L, th, sym=False, do_kappa=True, group=None):
    L = np.asarray(L); th = np.asarray(th, float); V = float(L.prod())
    ps = pstar_plus(th, L)
    if sym:
        KA, wA, scA, KB, wB = grids_sym(int(L[0]), th[0])
    else:
        KA, scA, KB = grids_full(L, th); wA = np.ones(len(KA)); wB = np.ones(len(KB))
    A = accumulate(ps, KA, wA, V, scA, pair=True)
    B = accumulate(ps, KB, wB, V)
    res = {"ps": ps, "v": float((1 + wsR(ps)[0]/wsR(ps)[2])/2), "minden": min(A["minden"], B["minden"])}
    for xi in (1.0, 0.0):
        EW = A["EW"][xi] + B["EW"][xi]
        if sym:
            EW = sum(U @ EW @ U.conj().T for U in group)/len(group)
        EW = 0.5*(EW + EW.conj().T)
        res["EW_%g" % xi] = EW
        res["Edelta_%g" % xi] = np.trace(EW).real/4
    EW0 = traceless(res["EW_1"])
    res["Vdelta"] = (A["vtr"] + B["vtr"])/16
    res["cov0"] = A["cov0"] + B["cov0"]
    res["trEW0sq"] = np.trace(EW0 @ EW0).real
    res["Ekk"] = kappa2(ps, KB, wB, V) if do_kappa else np.nan
    res["Es2"] = (res["trEW0sq"] + res["cov0"] + res["Ekk"])/4
    res["chA"] = A; res["chB"] = B
    return res
