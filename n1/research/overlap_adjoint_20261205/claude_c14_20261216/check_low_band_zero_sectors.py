# Checks for low_band_zero_sectors.md. Single thread, small memory.
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["MKL_NUM_THREADS"]="1"
import numpy as np, itertools, time
t0=time.time()
# ---------- (A) free thermal half overlap: v(p), Y_free, n(eps)/eps^2 ----------
def v_free(p):  # p: (...,4)
    s2=np.sum(np.sin(p)**2,axis=-1); b=np.sum(1-np.cos(p),axis=-1)
    w=np.sqrt(s2+(b-1)**2); return 0.5*(1+(b-1)/w)
def free_stats(N,beta):
    k=2*np.pi*np.arange(N)/N; k0=2*np.pi*(np.arange(N)+0.5)/N
    Y=0.0; cnt=0
    P=np.stack(np.meshgrid(k,k,k,indexing='ij'),-1).reshape(-1,3)
    vs=[]
    for q0 in k0:
        p=np.concatenate([P,np.full((P.shape[0],1),q0)],1)
        v=v_free(p); sel=v<=1/beta
        Y+=3*np.sum((1-v[sel])/v[sel]); vs.append(v[sel])
    V=N**4; vs=np.sort(np.concatenate(vs))
    return Y/V, vs, V
print("(A) free thermal overlap low band")
for N,beta in [(48,20.0),(64,20.0),(64,40.0),(96,40.0)]:
    Y,vs,V=free_stats(N,beta)
    pred=(3/(2*np.pi**2))*(2/beta-1/beta**2)
    # n(eps)=3*#{p: v<=eps}/V ; sup over eps in sample of n/eps^2
    n=3*np.arange(1,len(vs)+1)/V
    ratio=np.max(n/vs**2)
    print(f"N={N} beta={beta}: Y_free={Y:.6f}  (3/2pi^2)(2/b-1/b^2)={pred:.6f}  rel={Y/pred-1:+.4f}  sup n/eps^2={ratio:.4f}  3/(2pi^2)={3/(2*np.pi**2):.4f}  vmin*N^2={vs[0]*N*N:.4f} (pi^2/4={np.pi**2/4:.4f})")
# ---------- (B) one-loop exponents ----------
Nc=2; b0=11/3*Nc-(1/2)*(4/3)*Nc; g0=6*Nc  # gamma_0 = 6 C_A for adjoint mass
print("(B) b0=",b0," gamma0(adjoint mass)=",g0," gamma0/(2b0)=",g0/(2*b0))
# ---------- (C) adjoint overlap on L^3 x T lattice: toron zero modes ----------
L,T=3,4; sites=list(itertools.product(range(L),range(L),range(L),range(T))); idx={s:i for i,s in enumerate(sites)}; Vs=len(sites)
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); s3=np.array([[1,0],[0,-1]],complex); I2=np.eye(2)
sig=[s1,s2,s3]
def adj(U): return np.array([[0.5*np.trace(sig[a]@U@sig[b]@U.conj().T).real for b in range(3)] for a in range(3)])
# Euclidean chiral gamma matrices
Z=np.zeros((2,2)); 
def blk(a,b,c,d): return np.block([[a,b],[c,d]])
gam=[blk(np.zeros((2,2)),-1j*sig[k],1j*sig[k],np.zeros((2,2))) for k in range(3)]+[blk(np.zeros((2,2)),I2,I2,np.zeros((2,2)))]
g5=gam[0]@gam[1]@gam[2]@gam[3]
def expm_su2(X): # X = sum c_a sigma_a, returns exp(i X)
    c=np.array([0.5*np.trace(X@s).real for s in sig]); th=np.linalg.norm(c)
    if th==0: return I2.copy()
    n=c/th; return np.cos(th)*I2+1j*np.sin(th)*(n[0]*s1+n[1]*s2+n[2]*s3)
def build_D(links):
    dim=12*Vs; X=np.zeros((dim,dim),complex)
    for s in sites:
        i=idx[s]; X[12*i:12*i+12,12*i:12*i+12]+=4*np.eye(12)-np.eye(12)   # Wilson r=1, mass -1
        for mu in range(4):
            sn=list(s); sn[mu]+=1; sign=1.0
            ext=(L,L,L,T)[mu]
            if sn[mu]==ext:
                sn[mu]=0
                if mu==3: sign=-1.0   # antiperiodic spin time
            j=idx[tuple(sn)]; R=adj(links[(s,mu)])
            X[12*i:12*i+12,12*j:12*j+12]+=-np.kron(R,(np.eye(4)-gam[mu])/2)*sign     # forward: (1-gamma)/2 U
            X[12*j:12*j+12,12*i:12*i+12]+=-np.kron(R.T,(np.eye(4)+gam[mu])/2)*sign   # backward: (1+gamma)/2 U^dagger
    assert np.allclose(g5,g5.conj().T) and np.allclose(g5@g5,np.eye(4))
    G5=np.kron(np.eye(Vs),np.kron(np.eye(3),g5))
    assert np.allclose(G5@X@G5,X.conj().T)   # gamma5-hermiticity
    H=G5@X; H=(H+H.conj().T)/2
    w,Uv=np.linalg.eigh(H)
    with np.errstate(all='ignore'): sgn=(Uv*np.sign(w))@Uv.conj().T
    assert np.all(np.isfinite(sgn)) and np.allclose(sgn@sgn,np.eye(dim),atol=1e-8)
    with np.errstate(all='ignore'): D=(np.eye(dim)+G5@sgn)/2
    nu=-np.sum(np.sign(w))/2; gap=np.min(np.abs(w))
    return D,nu,gap
def plaq_max(links):
    m=0
    for s in sites:
        for mu in range(4):
            for nu_ in range(mu+1,4):
                def sh(x,d):
                    y=list(x); y[d]=(y[d]+1)%(L,L,L,T)[d]; return tuple(y)
                P=links[(s,mu)]@links[(sh(s,mu),nu_)]@links[(sh(s,nu_),mu)].conj().T@links[(s,nu_)].conj().T
                m=max(m,np.linalg.norm(I2-P,2))
    return m
def field(alpha=0.0,seam=True,noise=0.0,rng=None):
    links={}
    for s in sites:
        for mu in range(4):
            U=I2.copy()
            if mu==0 and alpha!=0: U=expm_su2(((-1)**s[3])*alpha*s3)
            if mu==3 and s[3]==T-1 and seam: U=1j*s1
            if noise>0: U=expm_su2(noise*sum(rng.standard_normal()*a for a in sig))@U
            links[(s,mu)]=U
    return links
rng=np.random.default_rng(1)
print("(C) adjoint half overlap, lattice 3^3 x 4, antiperiodic spin time")
for name,kw in [("identity",dict(seam=False)),("seam i*sigma1, alpha=0",dict(seam=True)),
                ("seam, alpha=1e-3",dict(seam=True,alpha=1e-3)),
                ("seam, alpha=0.05",dict(seam=True,alpha=0.05)),
                ("seam, alpha=0.2",dict(seam=True,alpha=0.2)),
                ("seam, alpha=1e-3, noise 1e-3",dict(seam=True,alpha=1e-3,noise=1e-3,rng=rng)),
                ("identity, noise 1e-3",dict(seam=False,noise=1e-3,rng=rng))]:
    lk=field(**kw); D,nu,gap=build_D(lk)
    sv=np.linalg.svd(D,compute_uv=False); sv=np.sort(sv)
    ker=int(np.sum(sv<1e-9))
    print(f"  {name:32s} max|1-U_p|={plaq_max(lk):.2e} |H|gap={gap:.3f} index={nu:+.1f} dim ker D={ker} (h={ker/4}) smallest 6 sv: {np.array2string(sv[:10],formatter={"float_kind":lambda x:"%.1e"%x})}")
print("time %.1fs"%(time.time()-t0))
