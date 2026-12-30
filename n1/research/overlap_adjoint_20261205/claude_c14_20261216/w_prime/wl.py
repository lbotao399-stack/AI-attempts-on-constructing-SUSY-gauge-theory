# (W_l) decomposition test (2D U(1), half overlap, Wilson rho=1, antiperiodic time).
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
print(f"## wl model={model} amp={amp} N={n} ls={LS} seed={seed} nsamp={NS} taus={TAUS}")
print("# s l tau k | tot E2 E3 E4 E5 /k | res_dec res_X | D2/k Swf/k Swb2/k Slas/k | telmax | E4/(lD2) E5/(lD2) E5/(l^2D2) E5/(lSwf) E4/(lSwf) | tot/(k tau^4) E5/(k tau^4) | E4b/k(proved bnd) E3b/k | E5face/k (E5-E5face)/k (E5-E5face)/Slas")
for s in range(NS):
    U=field(model,amp,n); Us=seam(U,n)
    H=wilson_X(Us,n); H*=sg[:,None]
    w,Z=sla.eigh(H,overwrite_a=True,driver='evd'); del H
    Sg=(Z*np.sign(w))@Z.conj().T
    Sg*=0.25*(sg[:,None]+sg[None,:])     # Re D - 1/2 = (chi Sg + Sg chi)/4
    Sg[np.diag_indices_from(Sg)]+=0.5
    tmax=max(TAUS)/min(LS)
    vv,Psi=sla.eigh(Sg,overwrite_a=True,subset_by_value=(-1.0,tmax**2)); del Sg; vv=np.clip(vv,0,1); kmax=len(vv)
    ZH=Z.conj().T
    def Sact(f,fun): return Z@(fun(np.abs(w))[:,None]*(ZH@f))
    DPsi=0.5*(Psi+sg[:,None]*(Z@(np.sign(w)[:,None]*(ZH@Psi))))
    XPsi=sg[:,None]*Sact(sg[:,None]*Psi,lambda a:a)            # X = chi S chi
    YPsi=sg[:,None]*Sact(sg[:,None]*Psi,lambda a:1/(1+a))      # (1+X)^-1
    T,Ts,Bp,Bsp,inc,incs=mkops(Us)
    wpl=np.abs(1-plaq(Us))**2; wf=wpl+np.roll(wpl,1,0)+np.roll(wpl,1,1)+np.roll(np.roll(wpl,1,0),1,1)
    for l in LS:
        nc=n//l; Tr=tree(Us,n,l); Q=blockQ(Tr,n,l); Ub=coarseU(Us,n,l)
        plb=np.abs(1-plaq(Ub)); Wb=np.maximum.reduce([plb,np.roll(plb,1,0),np.roll(plb,1,1),np.roll(np.roll(plb,1,0),1,1)])
        # in-block tree lassos h_mu(y) = T(y)U_mu(y)conj(T(y+mu)), y,y+mu in same block; lam_mu(y)=|1-h|^2 (0 otherwise)
        lam=[]
        for mu in (0,1):
            h=Tr*Us[mu]*np.conj(np.roll(Tr,-1,mu)); inb=((np.arange(n)%l)<l-1)
            msk=inb[:,None]*np.ones((1,n),bool) if mu==0 else np.ones((n,1),bool)*inb[None,:]
            lam.append(np.where(msk,np.abs(1-h)**2,0.0))
        slab0=[(np.arange(n)%l==0),(np.arange(n)%l==l-1)]
        # face operators l^{1/2} F^-_mu (bottom face y_mu = l X_mu), l^{1/2} F^+_mu (top face y_mu = l X_mu + l-1): coefficient l^{1-d/2} T(y)
        ncc=2*nc*nc; Ff={}
        for mu in (0,1):
            for side,off in (('-',0),('+',l-1)):
                Fm=np.zeros((ncc,nn),complex)
                for x0 in range(n):
                    for x1 in range(n):
                        if (x0,x1)[mu]%l!=off: continue
                        I=(x0//l)*nc+(x1//l); j=x0*n+x1
                        Fm[2*I,2*j]=Tr[x0,x1]; Fm[2*I+1,2*j+1]=Tr[x0,x1]
                Ff[(mu,side)]=Fm*l**(1-d/2)
        def Tb(f,mu):
            g=f.reshape(nc,nc,2,f.shape[1]); return (Ub[mu][:,:,None,None]*np.roll(g,-1,mu)).reshape(f.shape)
        def Tbs(f,mu):
            g=f.reshape(nc,nc,2,f.shape[1]); return (np.conj(np.roll(Ub[mu],1,mu))[:,:,None,None]*np.roll(g,1,mu)).reshape(f.shape)
        def cspin(f,A):
            g=f.reshape(nc*nc,2,f.shape[1]); return np.einsum('ab,ibk->iak',A,g).reshape(f.shape)
        for tau in TAUS:
            t=tau/l; sel=np.sqrt(vv)<=t; k=int(sel.sum())
            if k==0: continue
            Pi=Psi[:,sel]; DPi=DPsi[:,sel]; M=Pi.conj().T@DPi
            gM=l*M@np.linalg.inv(np.eye(k)+(l-1)*M)
            XPi=XPsi[:,sel]; YPi=YPsi[:,sel]
            DWPi=sum(inc(Pi,mu) for mu in (0,1)); DWlPi=sum(Pi-Bp(Pi,mu,l) for mu in (0,1))
            tot=Q@(DWlPi-2*Pi@gM)
            E2=2*(l-1)*Q@(Pi@(M@gM)); E3=2*l*Q@((XPi-Pi)@M); E4=l*Q@(Pi-XPi); E5=Q@(DWlPi-l*DWPi)
            res=np.abs(tot-E2-E3-E4-E5).max()
            G=[incs(YPi,1),incs(YPi,0)]   # G_mu = sum_{nu != mu} inc_nu^* Y
            resX=np.abs((Pi-XPi)+inc(G[0],0)+inc(G[1],1)).max()
            D2=sum(hs(inc(Pi,mu)) for mu in (0,1))
            rho=site(Pi); rhob=(np.abs(Q@Pi)**2).sum(1).reshape(nc*nc,2).sum(1).reshape(nc,nc)
            Swf=float((wf*rho).sum()); Swb2=float((Wb**2*rhob).sum()); Slas=float(((lam[0]+lam[1])*rho).sum())
            # telescoping lemma per mu, and proved E4 bound l*sum_mu sqrt(6/l slab + 3 lasso)
            telmax=0.0; e4b=0.0
            for mu in (0,1):
                Gm=G[mu]; lhs=hs(Q@inc(Gm,mu))
                gm=site(spin(Gm,Pm[mu])); gp=site(spin(Gm,Pp[mu]))
                s0=slab0[0][:,None]*np.ones((1,n),bool) if mu==0 else np.ones((n,1),bool)*slab0[0][None,:]
                s1=slab0[1][:,None]*np.ones((1,n),bool) if mu==0 else np.ones((n,1),bool)*slab0[1][None,:]
                slab=float(gm[s0].sum()+gp[s1].sum())
                las=float((lam[mu]*np.roll(gm,-1,mu)).sum()+(lam[mu]*gp).sum())
                rhs=6/l*slab+3*las; telmax=max(telmax,lhs/rhs); e4b+=np.sqrt(rhs)
            e4b=(l*e4b)**2
            e3b=4*tau**2*hs(XPi-Pi)
            n2=[hs(x) for x in (tot,E2,E3,E4,E5)]
            E5f=0
            for mu in (0,1):
                Am=Q@Pi-Ff[(mu,'-')]@Pi; Ap=Q@Pi-Ff[(mu,'+')]@Pi
                E5f=E5f+cspin(Am-Tb(Am,mu),Pm[mu])+cspin(Ap-Tbs(Ap,mu),Pp[mu])
            face=(hs(E5f),hs(E5-E5f))
            print(f"{s} {l} {tau:.2f} {k:3d} | "+" ".join(f"{x/k:.3e}" for x in n2)+f" | {res:.1e} {resX:.1e} | {D2/k:.3e} {Swf/k:.3e} {Swb2/k:.3e} {Slas/k:.3e} | {telmax:.3f} | "
                  f"{n2[3]/(l*D2):.3e} {n2[4]/(l*D2):.3e} {n2[4]/(l*l*D2):.3e} {n2[4]/(l*max(Swf,1e-300)):.3e} {n2[3]/(l*max(Swf,1e-300)):.3e} | {n2[0]/(k*tau**4):.3e} {n2[4]/(k*tau**4):.3e} | {e4b/k:.3e} {e3b/k:.3e} | {face[0]/k:.3e} {face[1]/k:.3e} {(face[1]/max(Slas,1e-300)):.3e}",flush=True)
    del Z,ZH,DPsi,XPsi,YPsi,Psi
    print(f"   [sample {s} {time.time()-T0:.1f}s]",flush=True)
