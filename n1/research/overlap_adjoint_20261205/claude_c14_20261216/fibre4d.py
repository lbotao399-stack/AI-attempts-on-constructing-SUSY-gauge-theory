# One-link fibre of the 4D SU(2) adjoint half overlap (kernel of CC/check_low_band_zero_sectors.py (C):
# Wilson r=1 mass -1, D=(1+G5 sign(G5 X))/2, antiperiodic spin time, seam links i*sigma1 on t=T-1 (J5 field)).
# Fibre: U_l = exp(i z.sigma) U_l^0, z in R^3. f = p_0 = |det D|^{1/2}.
# pi_e ∝ prod_{p∋l} exp((beta/2)Tr U_p) w(U_p) x Haar density; w = exact SU(2) convolution of the bump of gauge_weight.md.
# Usage: python3 fibre4d.py L T alpha noise seed mode [args]
#   mode=line  axis npts         : log f, v_min, 4*G1 and |d log f/ds| along z = s e_axis
#   mode=grid  m                 : 3D grid (2m+1)^3 on the admitted fibre; log Phi, log Phi^w for several beta
import os, sys, time, itertools, warnings
for k in ["OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","MKL_NUM_THREADS"]: os.environ[k]="1"
import numpy as np
warnings.filterwarnings('ignore')
L=int(sys.argv[1]); T=int(sys.argv[2]); alpha=float(sys.argv[3]); noise=float(sys.argv[4]); seed=int(sys.argv[5]); mode=sys.argv[6]
rng=np.random.default_rng(seed)
seam=alpha>=0; alpha=max(alpha,0.0)  # alpha<0: no i*sigma1 seam (trivial background)
dims=(L,L,L,T); sites=list(itertools.product(*[range(d) for d in dims])); idx={s:i for i,s in enumerate(sites)}; Vs=len(sites); n=12*Vs
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); s3=np.array([[1,0],[0,-1]],complex); I2=np.eye(2); sig=[s1,s2,s3]
def adj(U): return np.array([[0.5*np.trace(sig[a]@U@sig[b]@U.conj().T).real for b in range(3)] for a in range(3)])
def ex(c):  # exp(i c.sigma)
    th=np.linalg.norm(c)
    if th==0: return I2.copy()
    m=c/th; return np.cos(th)*I2+1j*np.sin(th)*(m[0]*s1+m[1]*s2+m[2]*s3)
def blk(a,b,c,d): return np.block([[a,b],[c,d]])
gam=[blk(np.zeros((2,2)),-1j*sig[k],1j*sig[k],np.zeros((2,2))) for k in range(3)]+[blk(np.zeros((2,2)),I2,I2,np.zeros((2,2)))]
g5=gam[0]@gam[1]@gam[2]@gam[3]
links={}
for s in sites:
    for mu in range(4):
        U=I2.copy()
        if mu==0 and alpha!=0: U=ex(((-1)**s[3])*alpha*np.array([0,0,1.]))
        if mu==3 and s[3]==T-1 and seam: U=1j*s1
        if noise>0: U=ex(noise*rng.standard_normal(3))@U
        links[(s,mu)]=U
def sh(x,d,e=1):
    y=list(x); y[d]=(y[d]+e)%dims[d]; return tuple(y)
def hop_blocks(s,mu,U):
    sn=list(s); sn[mu]+=1; sign=1.0
    if sn[mu]==dims[mu]:
        sn[mu]=0
        if mu==3: sign=-1.0
    j=idx[tuple(sn)]; R=adj(U); i=idx[s]
    return i,j,-np.kron(R,(np.eye(4)-gam[mu])/2)*sign,-np.kron(R.T,(np.eye(4)+gam[mu])/2)*sign
X0=np.zeros((n,n),complex)
for s in sites:
    i=idx[s]; X0[12*i:12*i+12,12*i:12*i+12]+=3*np.eye(12)
    for mu in range(4):
        i,j,F,B=hop_blocks(s,mu,links[(s,mu)])
        X0[12*i:12*i+12,12*j:12*j+12]+=F; X0[12*j:12*j+12,12*i:12*i+12]+=B
G5=np.kron(np.ones(Vs*3),np.diag(g5).real) if np.allclose(g5,np.diag(np.diag(g5))) else None
assert G5 is not None
lsite=(0,0,0,0); lmu=1; U0=links[(lsite,lmu)].copy()
i0,j0,F0,B0=hop_blocks(lsite,lmu,U0)
Pidx=np.r_[12*i0:12*i0+12,12*j0:12*j0+12]
def plaqs(Ul):
    lk=dict(links); lk[(lsite,lmu)]=Ul; out=[]
    s=lsite; mu=lmu
    for nu in range(4):
        if nu==mu: continue
        P=lk[(s,mu)]@lk[(sh(s,mu),nu)]@lk[(sh(s,nu),mu)].conj().T@lk[(s,nu)].conj().T; out.append(P)
        b=sh(s,nu,-1)
        P=lk[(b,mu)]@lk[(sh(b,mu),nu)]@lk[(s,mu)].conj().T@lk[(b,nu)].conj().T; out.append(P)
    return out
def chord(P): return np.linalg.norm(I2-P,2)
def ops(z,want_G1=False):
    Ul=ex(z)@U0; i,j,F,B=hop_blocks(lsite,lmu,Ul)
    X=X0.copy(); X[12*i:12*i+12,12*j:12*j+12]+=F-F0; X[12*j:12*j+12,12*i:12*i+12]+=B-B0
    H=G5[:,None]*X; H=0.5*(H+H.conj().T)
    w,Z=np.linalg.eigh(H)
    S=(Z*np.sign(w))@Z.conj().T
    D=0.5*(np.eye(n)+G5[:,None]*S)
    lf=0.5*np.linalg.slogdet(D)[1]
    v,Y=np.linalg.eigh(0.5*(D+D.conj().T)); v=np.clip(v,1e-300,1)
    out=dict(lf=lf,v=v,hgap=np.abs(w).min(),gloc=float(np.sum(np.abs(Y[Pidx,:])**2/v[None,:])))
    if want_G1:
        C0=Y.conj().T@Z; ZP=Z[Pidx,:].conj().T  # n x 24
        isq=1/np.sqrt(v)
        # G1 = (1/pi) int_R ||P (H+it)^{-1}|D|^{-1}(H-it)^{-1} P|| dt ; t = tan(phi), dt = sec^2 dphi
        ph=np.linspace(-np.pi/2,np.pi/2,121)[1:-1]; acc=[]
        for p in ph:
            t=np.tan(p); Cm=C0@((1/(w-1j*t))[:,None]*ZP); M=Cm.conj().T@(isq[:,None]*Cm)
            acc.append(np.linalg.norm(M,2)/np.cos(p)**2)
        acc=np.array(acc); out['G1']=np.trapezoid(acc,ph)/np.pi if hasattr(np,'trapezoid') else np.trapz(acc,ph)/np.pi
    return out
# exact SU(2) bump convolution w(theta), theta = angle of U (eigenvalues e^{+-i theta})
def fb(a):
    x=240**2*(2-2*np.cos(a)); out=np.zeros_like(a); m=x<1; out[m]=np.exp(-1/(1-x[m])); return out
amax=2*np.arcsin(1/480)
def wconv(theta):
    a=np.linspace(0,amax,201); c=np.linspace(-1,1,201)
    A,Cc=np.meshgrid(a,c,indexing='ij')
    cosb=np.clip(np.cos(theta)*np.cos(A)+np.sin(theta)*np.sin(A)*Cc,-1,1)
    I=fb(A)*np.sin(A)**2*fb(np.arccos(cosb))
    return np.trapezoid(np.trapezoid(I,c,axis=1),a) if hasattr(np,'trapezoid') else np.trapz(np.trapz(I,c,axis=1),a)
thg=np.linspace(0,2*amax,400); wg=np.array([wconv(t) for t in thg]); wg/=wg[0]
def wfun(theta): return np.interp(theta,thg,wg,right=0.0)
print(f"## 4D SU(2) adjoint overlap {dims}, J5 field alpha={alpha} seam={seam}, noise={noise} seed={seed}, link {lsite} mu={lmu}, n={n}",flush=True)
print(f"   max chord over 6 plaquettes at z=0: {max(chord(P) for P in plaqs(U0)):.3e} (cap 1/120={1/120:.3e}); w(0)=1, w support theta<{2*amax:.5f}",flush=True)
t0=time.time()
if mode=="line":
    ax=int(sys.argv[7]); npts=int(sys.argv[8]); smax=float(sys.argv[9]) if len(sys.argv)>9 else 2*np.arcsin(1/240)
    ss=np.linspace(-smax,smax,npts); res=[]
    for s in ss:
        z=np.zeros(3); z[ax]=s; o=ops(z,want_G1=True); res.append(o)
        ch=max(chord(P) for P in plaqs(ex(z)@U0))
        print(f"  s={s:+.5f} maxchord={ch:.3e} log f={o['lf']:+.6f} v_1..v_3={o['v'][0]:.3e},{o['v'][4]:.3e},{o['v'][8]:.3e} 4G1={4*o['G1']:.4e} g_endpoints={o['gloc']:.3e} |H|min={o['hgap']:.3f}",flush=True)
    lf=np.array([o['lf'] for o in res]); G=np.array([4*o['G1'] for o in res]); ds=ss[1]-ss[0]
    der=np.abs(np.diff(lf))/ds; Gm=np.maximum(G[1:],G[:-1])
    print(f"  check |dlogf/ds| <= 4 G1 (max over segment endpoints): max ratio = {np.max(der/Gm):.4f}",flush=True)
elif mode=="grid":
    m=int(sys.argv[7]); R=2*np.arcsin(1/240)*1.05; h=R/m
    pts=[]; 
    for a in itertools.product(range(-m,m+1),repeat=3):
        z=h*np.array(a,float); Ps=plaqs(ex(z)@U0); chs=[chord(P) for P in Ps]
        if max(chs)<1/120: pts.append((z,Ps))
    print(f"  grid h={h:.5f}, admitted points {len(pts)}",flush=True)
    lfs=[];lw=[];trs=[];vmin=[]
    for z,Ps in pts:
        o=ops(z); lfs.append(o['lf']); vmin.append(o['v'][0])
        th=[np.arccos(np.clip(0.5*np.trace(P).real,-1,1)) for P in Ps]
        rz=np.linalg.norm(z); haar=(np.sin(rz)/rz)**2 if rz>0 else 1.0
        lw.append(np.sum(np.log(np.maximum(wfun(np.array(th)),1e-300)))+np.log(haar)); trs.append(sum(0.5*np.trace(P).real for P in Ps))
    lfs=np.array(lfs); lw=np.array(lw); trs=np.array(trs); vmin=np.array(vmin)
    print(f"  log f range [{lfs.min():+.4f},{lfs.max():+.4f}], v_min range [{vmin.min():.3e},{vmin.max():.3e}], Wilson sum (1/2)Tr range [{trs.min():.6f},{trs.max():.6f}] (span*beta/2 <= beta/4800 check: span={trs.max()-trs.min():.3e} <= {12/28800/2*2:.3e})  [{time.time()-t0:.1f}s]",flush=True)
    def logPhi(lweight):
        lw2=lweight-lweight.max(); p=np.exp(lw2); p/=p.sum(); mm=lfs.max()
        return -np.log(np.sum(p*np.exp(lfs-mm)))
    Pw=logPhi(lw)
    for beta in [0,8,100,1000,4800,28800,1e5,1e6]:
        Pb=logPhi(lw+beta*trs)
        print(f"  beta={beta:>9g}: log Phi_e={Pb:.4f}  log Phi^w={Pw:.4f}  |diff|={abs(Pb-Pw):.4f} <= beta/4800={beta/4800:.4f}",flush=True)
print(f"   [{time.time()-t0:.1f}s]",flush=True)
