# (W'_l) second-order test; lines 1-64 = wl.py@4425ff2:1-64 (field generator, operators) verbatim except this header line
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
# ---- new (w_prime.md) ----
from math import comb
print(f"## wp model={model} amp={amp} N={n} ls={LS} seed={seed} nsamp={NS} taus={TAUS}")
print("# s l tau k | resK resN resId resBoch | E5 UE5 Lam2 sig2 Del2 Hmix cross XB /k | E5/(dC2Lam2) UE5/(dC2Lam2) | Lam2/(16t4k) E5/(4d(1-1/l)^2tau4k) sig2/(t4k) | Bmax/(.5Swf) XB/XBbnd | absH absS | P2 R2 /k | Swf/k Swb2/k | Lam2/Swf sig2/Swf | dC2Lam2/(lSwf+Swb2) E5/(lSwf+Swb2)")
for s in range(NS):
    U=field(model,amp,n); Us=seam(U,n)
    H=wilson_X(Us,n); H*=sg[:,None]
    w,Z=sla.eigh(H,overwrite_a=True,driver='evd'); del H
    Sg=(Z*np.sign(w))@Z.conj().T
    Sg*=0.25*(sg[:,None]+sg[None,:]); Sg[np.diag_indices_from(Sg)]+=0.5   # Re D = D^*D
    tmax=max(TAUS)/min(LS)
    vv,Psi=sla.eigh(Sg,overwrite_a=True,subset_by_value=(-1.0,tmax**2)); del Sg; vv=np.clip(vv,0,1)
    ZH=Z.conj().T
    def Sact(f,fun): return Z@(fun(w)[:,None]*(ZH@f))
    sgn=lambda a: np.where(a>=0,1.0,-1.0)
    DPsi=0.5*(Psi+sg[:,None]*Sact(Psi,sgn))
    T,Ts,Bp,Bsp,inc,incs=mkops(Us)
    def nab(f,mu): return f-T(f,mu)                      # nabla_mu = 1 - T_mu
    def nabs(f,mu): return f-Ts(f,mu)                    # nabla_mu^* = 1 - T_mu^*
    def lap2(f,mu): return 2*f-T(f,mu)-Ts(f,mu)          # 2 lap_mu
    wpl=np.abs(1-plaq(Us))**2; wf=wpl+np.roll(wpl,1,0)+np.roll(wpl,1,1)+np.roll(np.roll(wpl,1,0),1,1)
    for l in LS:
        nc=n//l; Tr=tree(Us,n,l); Q=blockQ(Tr,n,l); Ub=coarseU(Us,n,l)
        plb=np.abs(1-plaq(Ub)); Wb=np.maximum.reduce([plb,np.roll(plb,1,0),np.roll(plb,1,1),np.roll(np.roll(plb,1,0),1,1)])
        C2=comb(l,2)
        for tau in TAUS:
            t=tau/l; sel=np.sqrt(vv)<=t; k=int(sel.sum())
            if k==0: continue
            Pi=Psi[:,sel]; DPi=DPsi[:,sel]; M=Pi.conj().T@DPi
            UE5=sum(Pi-Bp(Pi,mu,l)-l*inc(Pi,mu) for mu in (0,1)); E5=Q@UE5
            # exact K-form: E5 = - sum_mu Q K_mu inc_mu^2 Pi, K_mu = sum_{i=0}^{l-2} (l-1-i) B_mu^i
            E5K=0
            for mu in (0,1):
                g=inc(inc(Pi,mu),mu); acc=(l-1)*g; cur=g
                for i in range(1,l-1): cur=Bp(cur,mu); acc=acc+(l-1-i)*cur
                E5K=E5K-Q@acc
            resK=np.abs(E5-E5K).max()
            L2=[lap2(Pi,mu) for mu in (0,1)]
            resN=max(abs(hs(inc(inc(Pi,mu),mu))-hs(L2[mu])) for mu in (0,1))/max(hs(L2[0])+hs(L2[1]),1e-300)
            Lam2=hs(L2[0])+hs(L2[1])
            DelPi=-(L2[0]+L2[1])                                # Delta Pi
            # identity -Delta Pi = 4 D^*D Pi + V(S-1)Pi + (S-1)V^*Pi
            SmPi=Sact(Pi,np.abs)-Pi; sig2=hs(SmPi)
            VSm=sg[:,None]*Sact(SmPi,sgn)                       # V = chi sgnH
            Vs=Pi@(2*M.conj().T-np.eye(k))                      # V^* Pi = Pi (2M^*-1)
            SmVs=Sact(Vs,np.abs)-Vs
            resId=np.abs(-DelPi-(4*Pi@(M.conj().T@M)+VSm+SmVs)).max()
            # Bochner: ||Delta Pi||^2 = Lam2 + sum_{mu!=nu} ||nab_nu nab_mu Pi||^2 + 2 Re sum Tr (nab_mu Pi)^* B_munu Pi,  B_munu = [nab_mu, lap_nu]
            Hmix=0.0; cross=0.0; XB=0.0; Bmax=0.0
            for mu,nu in ((0,1),(1,0)):
                nm=nab(Pi,mu); Hmix+=hs(nab(nm,nu))
                Bmn=0.5*(nab(lap2(Pi,nu),mu)-lap2(nm,nu))
                c=complex(np.vdot(nm,Bmn)); cross+=2*c.real; XB+=2*abs(c)
                Bmax=max(Bmax,hs(Bmn))
            Del2=hs(DelPi); resB=abs(Del2-(Lam2+Hmix+cross))/Del2
            rho=site(Pi); Swf=float((wf*rho).sum())
            rhob=(np.abs(Q@Pi)**2).sum(1).reshape(nc*nc,2).sum(1).reshape(nc,nc); Swb2=float((Wb**2*rhob).sum())
            D2=sum(hs(inc(Pi,mu)) for mu in (0,1))
            XBb=2*np.sqrt((d-1)*D2*Swf)
            # S^2-1 = sum_{mu!=nu} inc_mu^* inc_nu ; P = nab_0^* lap_1 nab_0 ; R = rest
            S2=incs(inc(Pi,1),0)+incs(inc(Pi,0),1)
            absS=(np.sqrt(hs(incs(inc(Pi,1),0)))+np.sqrt(hs(incs(inc(Pi,0),1))))/np.sqrt(Del2)
            absH=np.sqrt(hs(S2))/np.sqrt(Del2)
            Pt=nabs(0.5*lap2(nab(Pi,0),1),0); P2=hs(Pt); R2=hs(S2-Pt)
            e5=hs(E5); ue5=hs(UE5); dC=d*C2*C2*Lam2
            print(f"{s} {l} {tau:.2f} {k:3d} | {resK:.1e} {resN:.1e} {resId:.1e} {resB:.1e} | "+" ".join(f"{x/k:.3e}" for x in (e5,ue5,Lam2,sig2,Del2,Hmix,cross,XB))+
                  f" | {e5/dC:.3e} {ue5/dC:.3e} | {Lam2/(16*t**4*k):.3e} {e5/(4*d*(1-1/l)**2*tau**4*k):.3e} {sig2/(t**4*k):.3e} | {Bmax/(0.5*max(Swf,1e-300)):.3e} {XB/max(XBb,1e-300):.3e} | {absH:.3e} {absS:.3e} | {P2/k:.3e} {R2/k:.3e} | {Swf/k:.3e} {Swb2/k:.3e} | {Lam2/max(Swf,1e-300):.3e} {sig2/max(Swf,1e-300):.3e} | {dC/max(l*Swf+Swb2,1e-300):.3e} {e5/max(l*Swf+Swb2,1e-300):.3e}",flush=True)
    del Z,ZH,DPsi,Psi
    print(f"   [sample {s} {time.time()-T0:.1f}s]",flush=True)
