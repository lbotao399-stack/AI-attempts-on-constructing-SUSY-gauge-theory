# 4D SU(2) adjoint toy: kernel H0=-1+sum_i inc_i (rho=r=1), D=(1+H0 S^{-1})/2, S=|H0|, X=chir S chir.
# Lattice Ls^3 x Lt, periodic links, antiperiodic fermion time (direction 3). Links U=exp(i eps a.sigma), a~N(0,1)^3 iid.
# Usage: python3 s4d.py L1xL2xL3xLt seed eps[,eps...]
import sys, time, numpy as np, scipy.sparse as sps, itertools, warnings
warnings.filterwarnings('ignore')
dims=tuple(int(x) for x in sys.argv[1].split("x")); seed=int(sys.argv[2]); epss=[float(e) for e in sys.argv[3].split(",")]
rng=np.random.default_rng(seed)
V=int(np.prod(dims)); nc=3; ns=4; n=V*nc*ns
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1.,-1.]).astype(complex); sig=[sx,sy,sz]
I2=np.eye(2)
gam=[np.kron(sx,s) for s in sig]+[np.kron(sy,I2)]          # Hermitian, anticommuting
chir=gam[0]@gam[1]@gam[2]@gam[3]; chir=0.5*(chir+chir.conj().T)
assert np.allclose(chir@chir,np.eye(4))
sites=list(itertools.product(*[range(L) for L in dims])); sid={s:i for i,s in enumerate(sites)}
def nb(s,mu,dd=1):
    t=list(s); t[mu]=(t[mu]+dd)%dims[mu]; return tuple(t)
def adj(U): return np.real(np.array([[0.5*np.trace(sa@U@sb@U.conj().T) for sb in sig] for sa in sig]))
def expsu2(a):
    th=np.linalg.norm(a); 
    if th==0: return np.eye(2,dtype=complex)
    nh=a/th; return np.cos(th)*np.eye(2)+1j*np.sin(th)*sum(nh[k]*sig[k] for k in range(3))
def run(eps):
    t0=time.time()
    Uf={(s,mu):expsu2(eps*rng.normal(size=3)) for s in sites for mu in range(4)}
    Ua={k:adj(u) for k,u in Uf.items()}
    # plaquette chords per (site, plane)
    chf=np.zeros(V); cha=np.zeros(V); fmax=0; amax=0
    chA={}
    for s in sites:
        for mu,nu in itertools.combinations(range(4),2):
            P=Uf[(s,mu)]@Uf[(nb(s,mu),nu)]@Uf[(nb(s,nu),mu)].conj().T@Uf[(s,nu)].conj().T
            Pa=Ua[(s,mu)]@Ua[(nb(s,mu),nu)]@Ua[(nb(s,nu),mu)].T@Ua[(s,nu)].T
            cf=np.linalg.norm(np.eye(2)-P,2); ca=np.linalg.norm(np.eye(3)-Pa,2)
            chA[(s,mu,nu)]=ca; fmax=max(fmax,cf); amax=max(amax,ca)
    # W(x)=30*max adjoint chord over faces with a vertex within graph distance 4 of x
    def dist(a,b): return sum(min((a[i]-b[i])%dims[i],(b[i]-a[i])%dims[i]) for i in range(4))
    Wx=np.zeros(V)
    for i,x in enumerate(sites):
        m=0
        for (s,mu,nu),ca in chA.items():
            vs=[s,nb(s,mu),nb(s,nu),nb(nb(s,mu),nu)]
            if min(dist(x,v) for v in vs)<=4: m=max(m,ca)
        Wx[i]=30*m
    # shifts with seam
    T=[]
    for mu in range(4):
        r=[];c=[];v=[]
        for s in sites:
            i=sid[s]; j=sid[nb(s,mu)]; R=Ua[(s,mu)].copy()
            if mu==3 and s[3]==dims[3]-1: R=-R
            for a in range(3):
                for b in range(3):
                    r.append(i*3+a); c.append(j*3+b); v.append(R[a,b])
        Tc=sps.csr_matrix((v,(r,c)),shape=(V*3,V*3)); T.append(sps.kron(Tc,sps.identity(4),format='csr'))
    I=sps.identity(n,format='csr'); Gm=[sps.kron(sps.identity(V*3),g,format='csr') for g in gam]; Ch=sps.kron(sps.identity(V*3),chir,format='csr')
    lap=[I-(t+t.getH())/2 for t in T]; dif=[(t-t.getH())/2 for t in T]
    H0=-I+sum(lap[i]+Gm[i]@dif[i] for i in range(4))
    com=lambda A,B:A@B-B@A
    P=0*I; RA=0*I; RB=0*I
    for i,j in itertools.combinations(range(4),2):
        P=P+(I-T[i]).getH()@lap[j]@(I-T[i])
        C=0.5*(I-T[i]).getH()@com(I-T[i],lap[j]); RA=RA+C+C.getH()
        RB=RB+Gm[j]@com(lap[i],dif[j])+Gm[i]@com(lap[j],dif[i])-Gm[i]@Gm[j]@com(dif[i],dif[j])
    R=(RA+RB).tocsr()
    e_pair=abs(H0.getH()@H0-I-P-R).max()
    Wv=np.repeat(Wx,12); Yv=1-np.sqrt(np.clip(1-Wv,0,None))
    Lap=(2*sum(lap)).tocsr()
    print(f"## 4D SU(2) adjoint {dims} eps={eps}: max fund chord={fmax:.4f} max adj chord={amax:.4f} maxW={Wx.max():.3f} pair-identity err={e_pair:.1e}",flush=True)
    lm=lambda A:np.linalg.eigvalsh(A).min()
    Rd=R.toarray(); Rd[np.diag_indices(n)]-=Wv; l1=lm(-Rd); Rd[np.diag_indices(n)]+=2*Wv; l2=lm(Rd); Rd[np.diag_indices(n)]-=Wv
    M=Rd@Rd; del Rd; M*=-1; M[np.diag_indices(n)]+=Wv**2; l3=lm(M); del M
    print(f"   lmin(W-R)={l1:+.3e} lmin(W+R)={l2:+.3e} lmin(W^2-R^2)={l3:+.3e}",flush=True)
    H=(Ch@H0).toarray(); w,Z=np.linalg.eigh(H); del H
    S=(Z*np.abs(w))@Z.conj().T; D=(Z*np.sign(w))@Z.conj().T; del Z
    D=Ch@D; D*=0.5; D[np.diag_indices(n)]+=0.5
    e_id=0.
    for _ in range(3):
        x=rng.normal(size=n)+1j*rng.normal(size=n); x/=np.linalg.norm(x)
        lhs=Lap@x; rhs=4*(D@(S@(D.conj().T@x)))+2*x-S@x-Ch@(S@(Ch@x)); e_id=max(e_id,np.abs(lhs-rhs).max())
    Snorm=np.abs(w).max()
    S[np.diag_indices(n)]-=np.sqrt(np.clip(1-Wv,0,None)); ls=lm(S); del S
    print(f"   |H|min={np.abs(w).min():.4f} (bound sqrt(1-maxW)={np.sqrt(max(1-Wx.max(),0)):.4f})  identity err (3 random vectors)={e_id:.1e}  lmin(S-sqrt(1-W))={ls:+.3e}  ||S||={Snorm:.3f}",flush=True)
    M=D.conj().T@D; M*=28; M[np.diag_indices(n)]+=(4-2*np.sqrt(2))*Wv
    Lc=Lap.tocoo(); np.subtract.at(M,(Lc.row,Lc.col),Lc.data); del Lc
    print(f"   lmin(28 D*D+(4-2sqrt2)W-(-Lap))={lm(M):+.3e}",flush=True); del M
    M=D+D.conj().T; del D; M*=0.5
    v,Psi=np.linalg.eigh(M); del M; v=np.clip(v,0,1)
    print("   t     k    <-Lap>   4<D*D>   off      2<Y>    (4-2r2)<W>  -<R_A>    -<R_B>")
    for t in [0.3,0.4,0.5,0.6,0.7]:
        sel=v<=t*t; k=int(sel.sum())
        if k==0: print(f"  {t:.2f}  0"); continue
        Pi=Psi[:,sel]; tr=lambda A:float(np.real(np.vdot(Pi,A@Pi)))/k
        dens=(np.abs(Pi)**2).sum(1); g=tr(Lap); a4=4*v[sel].sum()/k
        print(f"  {t:.2f} {k:4d}  {g:.5f}  {a4:.5f}  {g-a4:+.3e}  {2*Yv@dens/k:.5f}  {(4-2*np.sqrt(2))*Wv@dens/k:.5f}  {-tr(RA):+.2e} {-tr(RB):+.2e}")
    print(f"   [{time.time()-t0:.1f}s]",flush=True)
for e in epss: run(e)
