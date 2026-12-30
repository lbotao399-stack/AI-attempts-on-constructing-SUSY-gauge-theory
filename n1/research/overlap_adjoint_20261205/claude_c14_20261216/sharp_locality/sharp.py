# sharp.py: true constants for ||(D(U)-D(U'))phi||^2 vs local weights; overlap rho=1, H = g5 (D_W - 1)
# usage: sharp.py d L rep bg s pert p seed klist
#   rep: adj (SU(2) adjoint, 3 colours) | u1 (charge-1 sector of adjoint for U(1)-subgroup links)
#   bg: free | rand (links exp(i s g.sigma/2), g ~ N(0,1)^3; u1: exp(i s g))
#   pert: link (one link b0, rotation angle p about sigma_3) | all (every link, extra rand of size p) | cube (links inside a 2^d cube, rand p)
import sys, numpy as np, scipy.linalg as sl
d, L = int(sys.argv[1]), int(sys.argv[2]); rep, bg, s = sys.argv[3], sys.argv[4], float(sys.argv[5])
pert, p, seed = sys.argv[6], float(sys.argv[7]), int(sys.argv[8]); klist = [int(x) for x in sys.argv[9].split(',')]
rng = np.random.default_rng(seed)
s1 = np.array([[0,1],[1,0]],complex); s2 = np.array([[0,-1j],[1j,0]]); s3 = np.array([[1,0],[0,-1]],complex); I2 = np.eye(2)
sig = [s1,s2,s3]; Z2 = np.zeros((2,2))
gam = [np.block([[Z2,-1j*sg],[1j*sg,Z2]]) for sg in sig] + [np.block([[Z2,I2],[I2,Z2]])]
g5 = gam[0]@gam[1]@gam[2]@gam[3]
gam = gam[:d] if d < 4 else gam
N = L**d; nc = 3 if rep=='adj' else 1; ns = 4; nsite = nc*ns; n = N*nsite
coords = np.array(np.unravel_index(np.arange(N),(L,)*d)).T
def shift(i,mu): c = coords[i].copy(); c[mu] = (c[mu]+1)%L; return np.ravel_multi_index(tuple(c),(L,)*d)
nb = np.array([[shift(i,mu) for mu in range(d)] for i in range(N)])
def su2(v):
    th = np.linalg.norm(v)
    if th < 1e-15: return I2.copy()
    nv = v/th; return np.cos(th/2)*I2 + 1j*np.sin(th/2)*sum(nv[a]*sig[a] for a in range(3))
def ad(U): return np.array([[0.5*np.trace(sig[a]@U@sig[b]@U.conj().T).real for b in range(3)] for a in range(3)])
# links: adj -> SU(2) matrices; u1 -> angles
if rep=='adj':
    U = [[su2(s*rng.standard_normal(3)) if bg=='rand' else I2.copy() for mu in range(d)] for i in range(N)]
else:
    U = s*rng.standard_normal((N,d)) if bg=='rand' else np.zeros((N,d))
def cube_link(i,mu): return all(coords[i][nu] < 2 for nu in range(d)) and coords[i][mu] < 1
U2 = [[None]*d for i in range(N)] if rep=='adj' else U.copy()
b0 = (0,0)
for i in range(N):
    for mu in range(d):
        if pert=='link': on, v = (i,mu)==b0, np.array([0,0,p])
        elif pert=='all': on, v = True, p*rng.standard_normal(3)
        else: on, v = cube_link(i,mu), p*rng.standard_normal(3)
        if rep=='adj': U2[i][mu] = U[i][mu]@su2(v) if on else U[i][mu]
        else: U2[i,mu] = U[i,mu] + (v[2] if on else 0.0)
def link_op(Ux):
    return ad(Ux) if rep=='adj' else np.array([[np.exp(1j*Ux)]])
def build_H(Uf):
    DW = (d-1.0)*np.eye(n, dtype=complex)
    Pm = [0.5*(np.eye(4)-g) for g in gam]; Pp = [0.5*(np.eye(4)+g) for g in gam]
    for i in range(N):
        for mu in range(d):
            j = nb[i,mu]; A = link_op(Uf[i][mu] if rep=='adj' else Uf[i,mu])
            blk_f = -np.kron(A, Pm[mu])        # (x <- x+mu)
            blk_b = -np.kron(A.conj().T, Pp[mu])  # (x+mu <- x)
            DW[i*nsite:(i+1)*nsite, j*nsite:(j+1)*nsite] += blk_f
            DW[j*nsite:(j+1)*nsite, i*nsite:(i+1)*nsite] += blk_b
    G5 = np.kron(np.eye(N*nc), g5)
    return G5@DW, G5
H, G5 = build_H(U); H2, _ = build_H(U2)
assert np.allclose(H, H.conj().T) and np.allclose(H2, H2.conj().T)
lam, V = np.linalg.eigh(H); lam2, V2 = np.linalg.eigh(H2)
mu1, mu2 = np.abs(lam).min(), np.abs(lam2).min(); Hn = max(np.abs(lam).max(), np.abs(lam2).max())
sgn1 = (V*np.sign(lam))@V.conj().T; sgn2 = (V2*np.sign(lam2))@V2.conj().T
dD = 0.5*G5@(sgn1-sgn2); del sgn1, sgn2, H
eps = np.zeros((N,d))
for i in range(N):
    for mu in range(d):
        if rep=='adj': eps[i,mu] = np.linalg.norm(ad(U[i][mu])-ad(U2[i][mu]), 2)
        else: eps[i,mu] = abs(np.exp(1j*U[i,mu])-np.exp(1j*U2[i,mu]))
einf = eps.max()
Esite = np.zeros(N)
for i in range(N):
    for mu in range(d): Esite[i] += eps[i,mu]**2; Esite[nb[i,mu]] += eps[i,mu]**2
Ediag = np.repeat(Esite, nsite)
print('d=%d L=%d rep=%s bg=%s s=%g pert=%s p=%g seed=%d n=%d'%(d,L,rep,bg,s,pert,p,seed,n))
print('gaps |H|>=%.4f |H\'|>=%.4f  admissible(>=2^-1/2): %s  ||H||max=%.4f  eps_inf=%.4e  sum_b eps_b^2=%.4e'%(mu1,mu2,min(mu1,mu2)>=2**-0.5,Hn,einf,(eps**2).sum()))
sv = np.linalg.svd(dD, compute_uv=False); Cop = sv[0]**2/einf**2
print('C_op = ||dD||^2/eps_inf^2 = %.4f   proved <= d*maxE/(4 mu mu..)/eps^2: %.4f ; <= d^2/(4mu^2)*2 at mu^2=1/2: %.1f'%(Cop, d*Esite.max()/(4*mu1**2)/einf**2, d*d))
# Prop L form: W(Y) = sum_b eps_b^2 exp(-alpha dist(b,Y))
def pdist(a,b): dd = np.abs(coords[a]-coords[b]); return np.minimum(dd, L-dd).sum(-1)
Dist = np.array([pdist(np.arange(N), y) for y in range(N)])  # N x N
for alpha in [np.log(1+1/(4*d)), 0.5, 1.0, 2.0]:
    W = np.zeros(N)
    for i in range(N):
        for mu in range(d):
            if eps[i,mu] > 0: W += eps[i,mu]**2*np.exp(-alpha*np.minimum(Dist[i], Dist[nb[i,mu]]))
    Wd = np.repeat(W, nsite)
    C = np.linalg.norm(dD/np.sqrt(Wd)[None,:], 2)**2
    Sb = max(np.exp(-alpha*np.minimum(Dist[i],Dist[nb[i,mu]])).sum() for i in range(min(N,1)) for mu in range(d))
    print('PropL-form alpha=%.4f: C_PL = sup|dD phi|^2/sum eps^2 rho_b = %.4f (proved 4dS(alpha)=%.3e) ; S_b(finite lattice)=%.2f'%(alpha, C, 4*d*2/np.tanh(alpha/2)**d, Sb))
# resolvent-sandwich form: M = (d/(4 pi mu)) * int R'(t)^* E R'(t) dt ; K_ij = 2pi/(|l_i|+|l_j|) [same sign]
al = np.abs(lam2); same = (np.sign(lam2)[:,None]==np.sign(lam2)[None,:])
K = np.where(same, 2*np.pi/(al[:,None]+al[None,:]), 0.0)
def sandwich(X):  # int (H'-it)^{-1} X (H'+it)^{-1} dt  (X Hermitian), via eigenbasis
    Y = V2.conj().T@X@V2; return V2@(K*Y)@V2.conj().T
Mint = sandwich(np.diag(Ediag).astype(complex))  # = int R'^* E R' dt  (K symmetric)
A = dD.conj().T@dD
for mu_use, tag in [(2**-0.5,'mu=2^-1/2'),(mu1,'mu=|H| actual')]:
    M = (d/(4*np.pi*mu_use))*Mint; nm = np.linalg.norm(M,2); out = []
    for eta in [1e-6,1e-9,1e-12]:
        Lc = np.linalg.cholesky(M + eta*nm*np.eye(n)); X = sl.solve_triangular(Lc, A, lower=True); X = sl.solve_triangular(Lc, X.conj().T, lower=True)
        out.append(np.linalg.eigvalsh(0.5*(X+X.conj().T)).max())
    print('operator form (%s): sup_phi |dD phi|^2 / [(d/4pi mu) sum_b eps_b^2 <phi,N_b phi>] = %s (eta=1e-6,1e-9,1e-12; proved <= 1)'%(tag, ' '.join('%.4f'%x for x in out)))
del Mint, A
# HS form for low-mode projectors of D(U') and P = 1
D2 = 0.5*(np.eye(n) + G5@((V2*np.sign(lam2))@V2.conj().T))
ev, EV = np.linalg.eigh(D2.conj().T@D2); del D2
for k in klist + [n]:
    Pk = EV[:,:k]; P = Pk@Pk.conj().T
    lhs = np.linalg.norm(dD@Pk)**2
    Nk = sandwich(P); rhat = np.real(np.diag(Nk))*Ediag; trEN = rhat.sum()
    rhs = d/(4*np.pi*2**-0.5)*trEN; rhs_act = d/(4*np.pi*mu1)*trEN
    trHinvP = np.real(np.trace(Nk))/np.pi
    old = 4*d*(2/np.tanh(np.log(1+1/(4*d))/2)**d)**2*d*einf**2*k
    print('k=%5d (sigma_k=%.3e): |dD P|_HS^2=%.4e  new RHS(mu=2^-1/2)=%.4e ratio=%.4f  new RHS(mu act)=%.4e ratio=%.4f | c_unif=|dD P|^2/(eps^2 k)=%.4f (proved<=d^2=%d; old 4d^2S^2=%.2e) | c_tail=|dD P|^2/sum eps_b^2=%.4f (proved<=6d/mu^2=%d; old 48dS^2=%.2e) | tr(P|H\'|^-1)/k=%.4f'%(k, np.sqrt(max(ev[k-1],0)), lhs, rhs, lhs/rhs, rhs_act, lhs/rhs_act, lhs/(einf**2*k), d*d, old/(einf**2*k), lhs/(eps**2).sum(), 12*d, 48*d*(2/np.tanh(np.log(1+1/(4*d))/2)**d)**2, trHinvP/k))
