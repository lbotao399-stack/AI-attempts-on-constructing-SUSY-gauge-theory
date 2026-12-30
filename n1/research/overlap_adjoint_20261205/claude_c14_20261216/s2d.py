# 2D U(1) toy for Lemma S(a). Kernel H0 = -1 + sum_i inc_i, inc_i = lap_i + g_i diff_i (rho=r=1, = toy2d_u1.wilson_X),
# D = (1 + H0 S^{-1})/2, S = |H0| = (H0^* H0)^{1/2}, X = g5 S g5. Antiperiodic time (direction 0), U(1) charge 1.
# Usage: python3 s2d.py N seed mode model:sig[,model:sig...]   mode = trace | op
import sys, time, numpy as np, scipy.sparse as sps, warnings
warnings.filterwarnings('ignore')
N=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); mode=sys.argv[3]
specs=[(s.split(':')[0],float(s.split(':')[1])) for s in sys.argv[4].split(',')]
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); s3=np.diag([1.,-1.]).astype(complex)
G=[s1,s2]; I2=np.eye(2); V=N*N; n=2*V
def idx(a,b): return (a%N)*N+(b%N)
def field(model,sig):
    if model=='free': a=[np.zeros((N,N)),np.zeros((N,N))]
    elif model=='perim': a=[rng.normal(0,sig,(N,N)),rng.normal(0,sig,(N,N))]
    elif model=='area':
        F=rng.normal(0,sig,(N,N)); F-=F.mean(0,keepdims=True)
        a1=np.zeros((N,N)); a1[1:,:]=np.cumsum(F,0)[:-1,:]; a=[np.zeros((N,N)),a1]
    elif model=='flux':   # Q=sig units of flux, plaquette angle F=2 pi Q/N^2 everywhere
        Fq=2*np.pi*sig/N**2; x0=np.arange(N)[:,None]; x1=np.arange(N)[None,:]
        a1=Fq*x0*np.ones((N,N)); a0=np.zeros((N,N)); a0[N-1,:]=-Fq*N*np.arange(N); a=[a0,a1]
    g=rng.uniform(0,2*np.pi,(N,N))
    U=[np.exp(1j*(g+a[0]-np.roll(g,-1,0))),np.exp(1j*(g+a[1]-np.roll(g,-1,1)))]
    pl=U[0]*np.roll(U[1],-1,0)*np.conj(np.roll(U[0],-1,1))*np.conj(U[1])
    U[0]=U[0].copy(); U[0][N-1,:]*=-1      # fermion seam (flat)
    return U,np.abs(1-pl)
def shifts(U):
    T=[]
    for mu,(d0,d1) in enumerate([(1,0),(0,1)]):
        r=[];c=[];v=[]
        for x0 in range(N):
            for x1 in range(N):
                r.append(idx(x0,x1)); c.append(idx(x0+d0,x1+d1)); v.append(U[mu][x0,x1])
        Ts=sps.csr_matrix((v,(r,c)),shape=(V,V)); T.append(sps.kron(Ts,sps.identity(2),format='csr'))
    return T
def Wfield(ch):  # W(x) = 5 * max chord over faces with a vertex within graph distance 4 of x  (d=2: 5*binom(2,2))
    # face based at y has vertices y, y+e0, y+e1, y+e0+e1 ; vertex within distance 4 of x <=> base within the set below
    m=np.zeros((N,N))
    offs=set()
    for a in range(-5,6):
        for b in range(-5,6):
            for (u,v) in [(0,0),(1,0),(0,1),(1,1)]:
                if abs(a+u)+abs(b+v)<=4: offs.add((a,b))
    for (a,b) in offs: m=np.maximum(m,np.roll(np.roll(ch,-a,0),-b,1))
    return 5*m, m
def run(model,sig):
    t0=time.time()
    U,ch=field(model,sig); T=shifts(U); I=sps.identity(n,format='csr')
    Gm=[sps.kron(sps.identity(V),g,format='csr') for g in G]; G5=sps.kron(sps.identity(V),s3,format='csr')
    lap=[I-(t+t.getH())/2 for t in T]; dif=[(t-t.getH())/2 for t in T]
    inc=[lap[i]+Gm[i]@dif[i] for i in range(2)]
    H0=(-I+inc[0]+inc[1]).tocsr()
    i,j=0,1
    P=(I-T[i]).getH()@lap[j]@(I-T[i])
    Cm=(I-T[i])@lap[j]-lap[j]@(I-T[i]); RA=0.5*(I-T[i]).getH()@Cm; RA=RA+RA.getH()
    com=lambda A,B:A@B-B@A
    RB=Gm[j]@com(lap[i],dif[j])+Gm[i]@com(lap[j],dif[i])-Gm[i]@Gm[j]@com(dif[i],dif[j])
    R=RA+RB
    e_pair=abs((H0.getH()@H0-I-P-R)).max()
    Wx,mx=Wfield(ch); Wv=np.repeat(Wx.ravel(),2); w2v=(Wv/5)**2
    Lap=2*(lap[0]+lap[1])   # -Delta_U
    H=(G5@H0).toarray(); w,Z=np.linalg.eigh(H); del H
    hmin=np.abs(w).min()
    g5=np.tile([1.,-1.],V)
    S=(Z*np.abs(w))@Z.conj().T if mode=='op' else None
    D=(Z*np.sign(w))@Z.conj().T; del Z
    D*=0.5*g5[:,None]; D[np.diag_indices(n)]+=0.5
    out=f"## {model} sig={sig} N={N}  max chord={ch.max():.4f} rms chord={np.sqrt((ch**2).mean()):.4f} maxW={Wx.max():.3f} |H|min={hmin:.3f}  pair-identity err={e_pair:.1e}"
    if mode=='op':
        X=g5[:,None]*S*g5[None,:]
        e_id=np.abs(Lap.toarray()-(4*D@S@D.conj().T+2*np.eye(n)-S-X)).max()
        DD=D.conj().T@D
        Wd=np.diag(Wv); Rd=R.toarray()
        lm=lambda A:np.linalg.eigvalsh(0.5*(A+A.conj().T)).min()
        Y=np.diag(1-np.sqrt(np.clip(1-Wv,0,None)))
        out+=f"\n   identity -Lap=4DSD*+2-S-X err={e_id:.1e}; lmin(W-R)={lm(Wd-Rd):+.2e} lmin(W+R)={lm(Wd+Rd):+.2e} lmin(W^2-R^2)={lm(Wd@Wd-Rd@Rd):+.2e}"
        out+=f"\n   lmin(S-sqrt(1-W))={lm(S-np.diag(np.sqrt(np.clip(1-Wv,0,None)))):+.2e}  lmin(4(2d-1)D*D+2Y-(-Lap))={lm(12*DD+2*Y-Lap.toarray()):+.2e}  lmin(4(2d-1)D*D+(4-2sqrt2)W-(-Lap))={lm(12*DD+(4-2*np.sqrt(2))*Wd-Lap.toarray()):+.2e}"
        print(out+f"   [{time.time()-t0:.1f}s]",flush=True); return
    A=D+D.conj().T; del D; A*=0.5
    v,Psi=np.linalg.eigh(A); del A; v=np.clip(v,0,1)
    out+="\n   t      k   g=<-Lap>   4<D*D>    off=g-4<D*D>  bound(4-2r2)<W>   <W>     <w2>     -<R_A>    -<R_B>    rest(2nd ord)"
    for t in [0.03,0.05,0.08,0.1,0.13,0.17]:
        sel=v<=t*t; k=int(sel.sum())
        if k==0: continue
        Pi=Psi[:,sel]
        tr=lambda A:float(np.real(np.vdot(Pi,A@Pi)))/k
        g=tr(Lap); a4=4*float(v[sel].sum())/k; off=g-a4
        dens=(np.abs(Pi)**2).sum(1)
        Wt=float(Wv@dens)/k; w2t=float(w2v@dens)/k
        ra=-tr(RA); rb=-tr(RB)
        out+=f"\n  {t:.2f} {k:4d}  {g:.6f}  {a4:.6f}  {off:+.6f}     {(4-2*np.sqrt(2))*Wt:.5f}     {Wt:.5f}  {w2t:.2e}  {ra:+.2e}  {rb:+.2e}  {off-ra-rb:+.2e}"
    print(out+f"\n   [{time.time()-t0:.1f}s]",flush=True)
for m,s in specs: run(m,s)
