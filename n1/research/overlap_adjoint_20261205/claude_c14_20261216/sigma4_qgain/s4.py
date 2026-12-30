# S4: Hessian bound (Theorem H), (Sigma4), Q-gain decomposition test. Lines 2-64 = w_prime/wp.py@4af8ad0:2-64 verbatim.
# Field generator: lines marked [r1p] copied verbatim from residual_R1p/r1p.py@443ed44 (same rng order => same fields).
# Exact identity (w_ell.md 2):  Q(DW^(l) - 2 Dflat) Pi = E2 + E3 + E4 + E5
#   E2 = 2(l-1) Q Pi M g(M),  E3 = 2 l Q (X-1) Pi M,  E4 = l Q (1-X) Pi,  E5 = Q (DW^(l) - l DW) Pi
#   X = chi S chi, S = |H|, M = Pi^* D Pi, g(M) = l M (1+(l-1)M)^-1
# Lemma (w_ell.md 1.3): 1 - X = - sum_{mu != nu} inc_mu inc_nu^* (1+X)^-1
# Telescoping (w_ell.md 3.1): ||Q inc_mu G||^2 <= 6/l * slab_mu(G) + 3 * lasso_mu(G)
# usage: python3 wl.py N "l1,l2" seed model amp nsamp [taus]
import numpy as np, sys, time, warnings
import scipy.linalg as sla
warnings.filterwarnings('ignore')
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rzlib import gam, wilson_X, seam, tree, blockQ, coarseU, plaq
N=int(sys.argv[1]); LS=[int(a) for a in sys.argv[2].split(',')]; seed=int(sys.argv[3]); model=sys.argv[4]; amp=float(sys.argv[5]); NS=int(sys.argv[6])
TAUS=tuple(float(x) for x in sys.argv[7].split(',')) if len(sys.argv)>7 else (0.3,0.4,0.5,0.6,0.7)
rng=np.random.default_rng(seed)
def smooth_noise(n,xi):  # [r1p]
    k=2*np.pi*np.fft.fftfreq(n); K2=k[:,None]**2+k[None,:]**2
    f=np.real(np.fft.ifft2(np.fft.fft2(rng.normal(size=(n,n)))*np.exp(-K2*xi*xi/2)))
    return f/np.sqrt(np.mean(f**2))
def field(model,amp,n):  # [r1p]
    z=np.zeros((n,n))
    if model in('free','flux'): a=[z,z.copy()]
    elif model=='smooth': a=[smooth_noise(n,4.0),smooth_noise(n,4.0)]
    elif model=='perim': a=[rng.normal(0,amp,(n,n)),rng.normal(0,amp,(n,n))]
    elif model=='area':
        F=rng.normal(0,amp,(n,n)); F-=F.mean(0,keepdims=True)
        a1=np.zeros((n,n)); a1[1:,:]=np.cumsum(F,0)[:-1,:]; a=[z,a1]
    elif model in ('intra','intra_rand'):
        l0=LS[0]; A=np.arange(l0)
        if model=='intra': th=amp*np.sin(2*np.pi*A/l0+0.3)[:,None]*np.cos(2*np.pi*A/l0)[None,:]
        else: th=rng.normal(0,amp,(l0,l0)); th-=th.mean(0,keepdims=True)
        a=[np.tile(th,(n//l0,n//l0)),z.copy()]
    if model=='flux':
        F=2*np.pi*amp/n**2; x0=np.arange(n)[:,None]*np.ones((1,n)); x1=np.ones((n,1))*np.arange(n)[None,:]
        a=[np.where(x0==n-1,-F*n*x1,0.0),F*x0]
    g=rng.uniform(0,2*np.pi,(n,n))
    def links(c): return [np.exp(1j*(g+c*a[0]-np.roll(g,-1,0))),np.exp(1j*(g+c*a[1]-np.roll(g,-1,1)))]
    if model=='smooth':
        F=a[0]+np.roll(a[1],-1,0)-np.roll(a[0],-1,1)-a[1]; l=LS[0]
        Fb=F.reshape(n//l,l,n//l,l).sum((1,3)); return links(amp/np.sqrt(np.mean(Fb**2)))
    return links(1.0)
def hs(A): return float(np.vdot(A,A).real)
n=N; nn=2*n*n; d=2; sg=np.tile([1.,-1.],n*n)
Pm=[0.5*(np.eye(2)-gam[mu]) for mu in (0,1)]; Pp=[0.5*(np.eye(2)+gam[mu]) for mu in (0,1)]
def spin(f,A):
    g=f.reshape(n*n,2,f.shape[1]); return np.einsum('ab,ibk->iak',A,g).reshape(f.shape)
def mkops(Us):
    def T(f,mu,p=1):  # T_mu^p, p>=0
        g=f.reshape(n,n,2,f.shape[1])
        for _ in range(p): g=Us[mu][:,:,None,None]*np.roll(g,-1,mu)
        return g.reshape(f.shape)
    def Ts(f,mu,p=1):  # (T_mu^*)^p
        g=f.reshape(n,n,2,f.shape[1])
        for _ in range(p): g=np.conj(np.roll(Us[mu],1,mu))[:,:,None,None]*np.roll(g,1,mu)
        return g.reshape(f.shape)
    def Bp(f,mu,p=1): return spin(T(f,mu,p),Pm[mu])+spin(Ts(f,mu,p),Pp[mu])   # B_mu^p
    def Bsp(f,mu,p=1): return spin(Ts(f,mu,p),Pm[mu])+spin(T(f,mu,p),Pp[mu])  # (B_mu^*)^p
    def inc(f,mu): return f-Bp(f,mu)
    def incs(f,mu): return f-Bsp(f,mu)
    return T,Ts,Bp,Bsp,inc,incs
def site(v):  # (nn,k) -> per-site sum |.|^2 as (n,n)
    return (np.abs(v)**2).sum(1).reshape(n*n,2).sum(1).reshape(n,n)
T0=time.time()
# ---- new (sigma4_qgain.md) ----
from math import comb
PROPL=int(os.environ.get('PROPL','0'))
a5=1.476
print(f"## s4 model={model} amp={amp} N={n} ls={LS} seed={seed} taus={TAUS} propL={PROPL}")
print("# s l tau k | D2 Lam2 Hess sig2 S2m1 comm DPhi | resH resC | Hess/(t2D2) Lam2/Hess sig2/Hess S2m1/Hess | exc/Swfg Swfg/(t2Swf) | oldLam/newH | Swf/k Swb2/k comm/Swf Hess/Swf | propL | heat s: A B Bbnd rB")
U=field(model,amp,n); Us=seam(U,n)
H=wilson_X(Us,n); H*=sg[:,None]
w,Z=sla.eigh(H,overwrite_a=True,driver='evd'); del H
mu0=float(np.abs(w).min())
Sg=(Z*np.sign(w))@Z.conj().T
Sg*=0.25*(sg[:,None]+sg[None,:]); Sg[np.diag_indices_from(Sg)]+=0.5
tmax=max(TAUS)/min(LS)
vv,Psi=sla.eigh(Sg,overwrite_a=True,subset_by_value=(-1.0,tmax**2)); del Sg; vv=np.clip(vv,0,1)
ZH=Z.conj().T
def Sact(f,fun): return Z@(fun(w)[:,None]*(ZH@f))
sgn=lambda a: np.where(a>=0,1.0,-1.0)
def Dact(f): return 0.5*(f+sg[:,None]*Sact(f,sgn))
DPsi=Dact(Psi)
T,Ts,Bp,Bsp,inc,incs=mkops(Us)
def nab(f,mu): return f-T(f,mu)
def lap2(f,mu): return 2*f-T(f,mu)-Ts(f,mu)
wpl=np.abs(1-plaq(Us))**2; wf=wpl+np.roll(wpl,1,0)+np.roll(wpl,1,1)+np.roll(np.roll(wpl,1,0),1,1)
cpl=np.abs(1-plaq(Us))   # chord c_p, plaquette p(x;0,1) at corner x
# scalar covariant Laplacian -Delta (n^2 x n^2)
L=np.zeros((n*n,n*n),complex)
for x0 in range(n):
    for x1 in range(n):
        i=(x0*n+x1)
        for mu,(d0,d1) in enumerate([(1,0),(0,1)]):
            j=((x0+d0)%n)*n+(x1+d1)%n; u=Us[mu][x0,x1]
            L[i,i]+=2; L[i,j]-=u; L[j,i]-=np.conj(u)
Lw,LZ=np.linalg.eigh(L); del L; Lw=np.clip(Lw,0,None); LZH=LZ.conj().T
# directional scalar 2lap_mu spectral data (1D covariant along mu-lines)
LD=[]
for mu in (0,1):
    Lm=np.zeros((n*n,n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            i=(x0*n+x1); d0,d1=((1,0),(0,1))[mu]
            j=((x0+d0)%n)*n+(x1+d1)%n; u=Us[mu][x0,x1]
            Lm[i,i]+=2; Lm[i,j]-=u; Lm[j,i]-=np.conj(u)
    lw,lz=np.linalg.eigh(Lm); del Lm; LD.append((np.clip(lw,0,None),lz))
def bandw(G,mu):  # per-eigenvalue weights |<e,G>|^2 summed over spin and columns
    lw,lz=LD[mu]; k=G.shape[1]; g=G.reshape(n*n,2,k)
    return lw,sum((np.abs(lz.conj().T@g[:,a,:])**2).sum(1) for a in (0,1))
def heat(G,s):
    k=G.shape[1]; g=G.reshape(n*n,2,k); out=np.empty_like(g)
    for a in (0,1): out[:,a,:]=LZ@(np.exp(-s*Lw)[:,None]*(LZH@g[:,a,:]))
    return out.reshape(G.shape)
for l in LS:
    nc=n//l; Tr=tree(Us,n,l); Q=blockQ(Tr,n,l); Ub=coarseU(Us,n,l)
    plb=np.abs(1-plaq(Ub)); Wb=np.maximum.reduce([plb,np.roll(plb,1,0),np.roll(plb,1,1),np.roll(np.roll(plb,1,0),1,1)])
    C2=comb(l,2)
    # tree lassos h_mu(y)=T(y)U_mu(y)conj(T(y+mu)) for y,y+mu in one block
    lam=[]
    for mu in (0,1):
        hm=Tr*Us[mu]*np.conj(np.roll(Tr,-1,mu)); same=np.ones((n,n),bool)
        idx=np.arange(n); last=(idx%l)==(l-1)
        if mu==0: same[last,:]=False
        else: same[:,last]=False
        lam.append(np.where(same,np.abs(1-hm)**2,0.0))
    def E5op(G): return Q@sum(G-Bp(G,mu,l)-l*inc(G,mu) for mu in (0,1))
    def lemR(G):  # Lemma R bound, theta=1
        tot=0.0
        for mu in (0,1):
            Gm=spin(G,Pm[mu]); Gp=spin(G,Pp[mu])
            Lmu=float((np.roll(lam[mu],1,mu)*site(Gm)).sum()+(lam[mu]*site(Gp)).sum())
            tot+=2*l*l*((6/l)*hs(G)+3*Lmu)+2*4*hs(G)
        return d*tot
    for tau in TAUS:
        t=tau/l; sel=np.sqrt(vv)<=t; k=int(sel.sum())
        if k==0: continue
        Pi=Psi[:,sel]; DPi=DPsi[:,sel]; M=Pi.conj().T@DPi
        rho=site(Pi); Swf=float((wf*rho).sum())
        rhob=(np.abs(Q@Pi)**2).sum(1).reshape(nc*nc,2).sum(1).reshape(nc,nc); Swb2=float((Wb**2*rhob).sum())
        den=a5*tau**4*k+l*Swf+Swb2
        phi=[nab(Pi,i) for i in (0,1)]
        D2=sum(hs(p) for p in phi)
        L2=[lap2(Pi,mu) for mu in (0,1)]; Lam2=hs(L2[0])+hs(L2[1])
        Hess=sum(hs(nab(phi[i],j)) for i in (0,1) for j in (0,1))
        formH=sum(float(np.vdot(phi[i],sum(lap2(phi[i],mu) for mu in (0,1))).real) for i in (0,1))
        resH=abs(formH-Hess)/Hess
        Dphi=[Dact(p) for p in phi]; DPhi=sum(hs(x) for x in Dphi)
        cm=[Dphi[i]-phi[i]@M for i in (0,1)]; comm=sum(hs(x) for x in cm)
        # commutator identity check: [D,nab_i]Pi = D nab_i Pi - nab_i D Pi
        resC=max(np.abs(cm[i]-(Dphi[i]-nab(DPi,i))).max() for i in (0,1))
        SmPi=Sact(Pi,np.abs)-Pi; sig2=hs(SmPi)
        S2=incs(inc(Pi,1),0)+incs(inc(Pi,0),1); S2m1=hs(S2)
        exc=Hess-12*DPhi
        gdens=site(phi[0])+site(phi[1]); Swfg=float((wf*gdens).sum())
        # old Prop Lambda bound (w_prime 2.4)
        XB=0.0
        for mu_,nu_ in ((0,1),(1,0)):
            nm=nab(Pi,mu_); Bmn=0.5*(nab(lap2(Pi,nu_),mu_)-lap2(nm,nu_)); XB+=2*abs(complex(np.vdot(nm,Bmn)))
        oldL=(4*t*t*np.sqrt(k)+2*np.sqrt(sig2))**2+XB
        # Prop L' check (sharp_locality 2.2): comm <= (d/(4 pi mu)) sum_i sum_b eps_b^(i)2 rhohat_b
        pl=float('nan')
        if PROPL and tau==max(TAUS):
            A=ZH@Pi; Cm=np.sign(w)[:,None]*np.sign(w)[None,:]>0
            Cm=np.where(Cm,2*np.pi/(np.abs(w)[:,None]+np.abs(w)[None,:]),0.0)
            Mn=Cm*(A@A.conj().T); del A,Cm
            dg=np.einsum('xa,xa->x',Z@Mn,np.conj(Z)).real; del Mn
            rs=dg.reshape(n*n,2).sum(1).reshape(n,n)       # per-site trace of N
            rb=[rs+np.roll(rs,-1,mu) for mu in (0,1)]       # rhohat_b, b=(x,mu): sites x, x+mu
            # i=0 twist: links b=(x,1) get plaquette (x-0hat;0,1) -> cpl at x-0hat ; i=1: links (x,0) get plaquette (x-1hat;0,1)
            rhs=(d/(4*np.pi*mu0))*float((np.roll(cpl,1,0)**2*rb[1]).sum()+(np.roll(cpl,1,1)**2*rb[0]).sum())
            pl=comm/rhs
        # heat-flow decomposition test
        hrow=[]
        for s_ in (1.0,float(l),l*l/4.0):
            Ps=heat(Pi,s_); PB=Pi-Ps
            Lam2s=sum(hs(lap2(Ps,mu)) for mu in (0,1))
            A_=d*C2*C2*Lam2s/den; B_=hs(E5op(PB))/den; Bb=lemR(PB)/den
            rB=hs(PB)/(Swf if Swf>1e-14 else tau**4*k)
            hrow.append(f"{s_:.1f}: {A_:.2e} {B_:.2e} {Bb:.2e} {rB:.2e}")
        # directional decomposition: dyadic bands of 2lap_mu; smooth bound C2*kap_hi, rough bound cR=(12l+8)^(1/2) (Lemma R, lassos omitted)
        cR=np.sqrt(12*l+8); edges=[0.0]+[2.0**j for j in range(-16,3)]; dy=0.0; one=0.0; ks=l**-1.5
        for mu in (0,1):
            lw,wt=bandw(Pi,mu); bd=0.0
            for a_,b_ in zip(edges[:-1],edges[1:]):
                m_=(lw>a_)&(lw<=b_) if a_>0 else (lw<=b_)
                bd+=min(C2*b_,cR)*np.sqrt(wt[m_].sum())
            dy+=d*bd*bd
            sm=C2*np.sqrt((lw[lw<=ks]**2*wt[lw<=ks]).sum()); ro=cR*np.sqrt(wt[lw>ks].sum())
            one+=d*(sm+ro)**2
        hrow.append(f"dir: {dy/den:.2e} {one/den:.2e}")
        # one-cut directional bound WITH lassos (Lemma R exact, theta=1), cut kappa in grid; value at l^-1.5 and min over grid
        def cutb(kap):
            tot=0.0
            for mu in (0,1):
                lw,lz=LD[mu]; k_=Pi.shape[1]; g=Pi.reshape(n*n,2,k_)
                lo=lw<=kap; hi=~lo
                sm=0.0; GB=np.empty_like(g)
                for a in (0,1):
                    c_=lz.conj().T@g[:,a,:]
                    sm+=float((lw[lo,None]**2*np.abs(c_[lo])**2).sum())
                    GB[:,a,:]=lz[:,hi]@c_[hi]
                GB=GB.reshape(Pi.shape)
                Gm=spin(GB,Pm[mu]); Gp=spin(GB,Pp[mu])
                Lmu=float((np.roll(lam[mu],1,mu)*site(Gm)).sum()+(lam[mu]*site(Gp)).sum())
                ro2=2*l*l*((6/l)*hs(GB)+3*Lmu)+8*hs(GB)
                tot+=d*(C2*np.sqrt(sm)+np.sqrt(ro2))**2
            return tot/den
        grid=[2.0**j for j in range(-14,3)]
        vals=[cutb(x) for x in grid]; j0=int(np.argmin(vals))
        hrow.append(f"cutL: {cutb(l**-1.5):.2e} {vals[j0]:.2e} {np.log2(grid[j0]):.0f}")
        sf=lambda a,b: a/b if b>1e-300 else float('nan')
        print(f"0 {l} {tau:.2f} {k:3d} | "+" ".join(f"{x/k:.3e}" for x in (D2,Lam2,Hess,sig2,S2m1,comm,DPhi))+
              f" | {resH:.1e} {resC:.1e} | {Hess/(t*t*D2):.3e} {Lam2/Hess:.3e} {sig2/Hess:.3e} {S2m1/Hess:.3e} | {sf(max(exc,0),Swfg):.3e} {sf(Swfg,t*t*Swf):.3e} | {oldL/Hess:.3e} | {Swf/k:.3e} {Swb2/k:.3e} {sf(comm,Swf):.3e} {sf(Hess,Swf):.3e} | {pl:.3e} | "+" | ".join(hrow),flush=True)
print(f"   [mu0={mu0:.4f} {time.time()-T0:.1f}s]",flush=True)
