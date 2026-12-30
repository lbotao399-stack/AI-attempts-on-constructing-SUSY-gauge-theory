# (R1') toy: sublattice decomposition of Z (2D U(1), half overlap, Wilson rho=1, antiperiodic time).
# Lines marked [rz] are copied verbatim from residual_Za/rz.py@d62a1ef (field generator, same rng order => same fields).
# Fine shift T_mu, l-hop overlap D_l := D[T -> T^l] = sum_a J_a D(Ubar g^(a)) J_a^*, J_a^* f (X) = T(lX+a) f(lX+a).
#   Z    = D(Ubar) Q - Q Dflat = Zsub + Zl,   Zsub = l^{-1} sum_a [D(Ubar) - D(Ubar g^(a))] J_a^*,   Zl = Q (D_l - Dflat)
#   Za   = D(Ua) Q - Q Dflat   = Zsuba + Zl, Zsuba = l^{-1} sum_a [D(Ua) - D(Ubar g^(a))] J_a^*
#   unblocked: zu = ||(D_l - Dflat) Pi||^2 = sum_a ||D(Ubar g^(a)) J_a^* Pi - J_a^* Dflat Pi||^2  (>= ||Zl Pi||^2)
# Prop L' (sharp_locality 2.2) checked per offset a: ||[D(Ubar)-D(Ubar g^(a))] P_a^{1/2}||^2_HS <= (d/(4 pi mu)) sum_b eps_ab^2 rhohat_ab
# usage: python3 r1p.py N "l1,l2" seed model amp nsamp [taus]
import numpy as np, sys, time, warnings
warnings.filterwarnings('ignore')
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rzlib import gam, idx, wilson_X, overlap, seam, tree, blockQ, coarseU, lassos, plaq
N=int(sys.argv[1]); LS=[int(a) for a in sys.argv[2].split(',')]; seed=int(sys.argv[3]); model=sys.argv[4]; amp=float(sys.argv[5]); NS=int(sys.argv[6])
TAUS=tuple(float(x) for x in sys.argv[7].split(',')) if len(sys.argv)>7 else (0.2,0.3,0.4,0.5)
rng=np.random.default_rng(seed)
def smooth_noise(n,xi):  # [rz]
    k=2*np.pi*np.fft.fftfreq(n); K2=k[:,None]**2+k[None,:]**2
    f=np.real(np.fft.ifft2(np.fft.fft2(rng.normal(size=(n,n)))*np.exp(-K2*xi*xi/2)))
    return f/np.sqrt(np.mean(f**2))
def field(model,amp,n):  # [rz]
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
def Hcoarse(Uc,nc):
    X=wilson_X(Uc,nc); sg=np.tile([1.,-1.],nc*nc); return sg[:,None]*X
def site2(v,nn):  # per-site sum over 2 spin comps of a (2nn,) real array -> (nn,)
    return v.reshape(nn,2).sum(1)
T0=time.time(); n=N; nn=2*n*n; d=2
print(f"## r1p model={model} amp={amp} N={n} ls={LS} seed={seed} nsamp={NS} taus={TAUS}")
print("# s l tau k | zz za zsub zsuba zl zu /k | zz/(k tau^4) zl/(k tau^4) zu/(k tau^4) | sumLHS_a RHS_L' maxratio_a /k | mu min_a mu' | "
      "Fg Fg_t W1 W1t W2t Wb2 Wbmax2 vr /k | dec_res inv_res | Fsub/k | wA w0 wl hop wu /k | mua | za4mua/wA zz4mu0/w0 zu4mul/wu")
for s in range(NS):
    U=field(model,amp,n); Us=seam(U,n)
    D,hmin,_,X=overlap(Us,n); del X
    v,Psi=np.linalg.eigh(0.5*(D+D.conj().T)); v=np.clip(v,0,1)
    tmax=max(TAUS)/min(LS); kmax=int((np.sqrt(v)<=tmax).sum()); Psi=np.ascontiguousarray(Psi[:,:kmax]); vv=v[:kmax]; del v
    DPsi=D@Psi; del D
    wfine=np.abs(1-plaq(U))**2
    for l in LS:
        nc=n//l; ncc=2*nc*nc
        T=tree(Us,n,l); Q=blockQ(T,n,l); Ub=coarseU(Us,n,l); G=lassos(Us,T,n,l)
        m=[G[mu].mean(2)/Ub[mu] for mu in (0,1)]
        Ua=[Ub[mu]*m[mu]/np.abs(m[mu]) for mu in (0,1)]
        vb=[2*(1-np.abs(m[mu])) for mu in (0,1)]
        D0,_,_,_=overlap(Ub,nc); Da,_,_,_=overlap(Ua,nc)
        H0c=Hcoarse(Ub,nc); mu0=np.min(np.abs(np.linalg.eigvalsh(H0c))); del H0c
        Hac=Hcoarse(Ua,nc); mua=np.min(np.abs(np.linalg.eigvalsh(Hac))); del Hac
        DW0=wilson_X(Ub,nc)+np.eye(ncc); DWa=wilson_X(Ua,nc)+np.eye(ncc)
        # l-hop fine Wilson operator on the low-mode columns: D_W^(l) = sum_mu [1 - P^-_mu T^l - P^+_mu T^-l]
        def Tl(f,mu,sgn):
            g=f.reshape(n,n,2,f.shape[1])
            for _ in range(l):
                if sgn>0: g=Us[mu][:,:,None,None]*np.roll(g,-1,mu)
                else: g=np.conj(np.roll(Us[mu],1,mu))[:,:,None,None]*np.roll(g,1,mu)
            return g.reshape(f.shape)
        def spin(f,A):
            g=f.reshape(n*n,2,f.shape[1]); return np.einsum('ab,ibk->iak',A,g).reshape(f.shape)
        DWlPsi=2*Psi.copy()
        for mu in (0,1):
            DWlPsi-=spin(Tl(Psi,mu,+1),0.5*(np.eye(2)-gam[mu]))+spin(Tl(Psi,mu,-1),0.5*(np.eye(2)+gam[mu]))
        # sublattice data
        offs=[(a0,a1) for a0 in range(l) for a1 in range(l)]
        Dsub=[]; Esub=[]; lamsub=[]; musub=[]; epsab=[]; rows=[]
        for (a0,a1) in offs:
            fa=[G[mu][:,:,a0*l+a1].copy() for mu in (0,1)]
            Dq,_,_,_=overlap(fa,nc); Dsub.append(Dq)
            Hq=Hcoarse(fa,nc); w,E=np.linalg.eigh(Hq); lamsub.append(w); Esub.append(E); musub.append(np.min(np.abs(w)))
            epsab.append([np.abs(1-fa[mu]/Ub[mu]) for mu in (0,1)])
            X0=np.arange(nc)[:,None]*np.ones((1,nc),int); X1=np.ones((nc,1),int)*np.arange(nc)[None,:]
            y0=(l*X0+a0).reshape(-1); y1=(l*X1+a1).reshape(-1); j=(y0%n)*n+(y1%n)
            r=np.empty(2*nc*nc,int); r[0::2]=2*j; r[1::2]=2*j+1
            ph=np.repeat(T[y0%n,y1%n],2)
            rows.append((r,ph))
        # Ubar^a plaquette weights (rz convention: max of |1-plaq| over 4 plaquettes at site), and max over sublattices
        plb=np.abs(1-plaq(Ua)); Wb=np.maximum.reduce([plb,np.roll(plb,1,0),np.roll(plb,1,1),np.roll(np.roll(plb,1,0),1,1)])
        Wbm=np.zeros((nc,nc))
        for (a0,a1) in offs:
            fa=[G[mu][:,:,a0*l+a1] for mu in (0,1)]; pl=np.abs(1-plaq(fa))
            Wbm=np.maximum(Wbm,np.maximum.reduce([pl,np.roll(pl,1,0),np.roll(pl,1,1),np.roll(np.roll(pl,1,0),1,1)]))
        win=wfine.reshape(nc,l,nc,l).mean((1,3))
        for tau in TAUS:
            t=tau/l; sel=np.sqrt(vv)<=t; k=int(sel.sum())
            if k==0: continue
            Pi=Psi[:,sel]; M=Pi.conj().T@DPsi[:,sel]; inv_res=np.abs(DPsi[:,sel]-Pi@M).max()
            gM=l*M@np.linalg.inv(np.eye(k)+(l-1)*M); DflPi=Pi@gM
            QPi=Q@Pi; QDfl=Q@DflPi
            zz=hs(D0@QPi-QDfl); za=hs(Da@QPi-QDfl)
            Zsub=np.zeros((ncc,k),complex); Zsuba=np.zeros((ncc,k),complex); QDl=np.zeros((ncc,k),complex)
            zu=0.0; sumL=0.0; RHS=0.0; maxr=0.0; Fg=0.0
            rho=(np.abs(Pi)**2).sum(1).reshape(n*n,2).sum(1).reshape(n,n)
            for ia,(r,ph) in enumerate(rows):
                JPi=ph[:,None]*Pi[r,:]; JDfl=ph[:,None]*DflPi[r,:]
                DJ=Dsub[ia]@JPi; QDl+=DJ/l
                dD=D0@JPi-DJ; Zsub+=dD/l; Zsuba+=(Da@JPi-DJ)/l
                zu+=hs(DJ-JDfl)
                lhs=hs(dD); sumL+=lhs
                # Prop L' RHS: H = H(Ubar) (gap mu0), H' = H(sublattice a); rhohat via H' eigenbasis
                E=Esub[ia]; w=lamsub[ia]; Pt=(E.conj().T@JPi); Pt=Pt@Pt.conj().T
                K=2*np.pi/(np.abs(w)[:,None]+np.abs(w)[None,:])*((w[:,None]*w[None,:])>0)
                Nm=E@(Pt*K)@E.conj().T; ns=site2(np.real(np.diag(Nm)),nc*nc).reshape(nc,nc)
                eab=epsab[ia]; rh=sum(float((eab[mu]**2*(ns+np.roll(ns,-1,mu))).sum()) for mu in (0,1))
                rhs_a=d/(4*np.pi*mu0)*rh; RHS+=rhs_a
                if rh>1e-24: maxr=max(maxr,lhs/rhs_a)
                # chain proxy: sum_b eps_ab^2 * fine density at the two sublattice endpoints
                rs=site2((np.abs(JPi)**2).sum(1),nc*nc).reshape(nc,nc)
                Fg+=sum(float((eab[mu]**2*(rs+np.roll(rs,-1,mu))).sum()) for mu in (0,1))
            DWlPi=DWlPsi[:,sel]; QDWl=Q@DWlPi
            wA=hs(DWa@QPi-2*QDfl); w0=hs(DW0@QPi-2*QDfl); wl=hs(QDWl-2*QDfl); hop=hs(DWa@QPi-QDWl); wu=hs(DWlPi-2*DflPi)
            Zl=QDl-QDfl; zl=hs(Zl); zsub=hs(Zsub); zsuba=hs(Zsuba)
            dec=max(np.abs(D0@QPi-QDfl-Zsub-Zl).max(),np.abs(Da@QPi-QDfl-Zsuba-Zl).max())
            rhob=(np.abs(QPi)**2).sum(1).reshape(nc*nc,2).sum(1).reshape(nc,nc)
            W1=float((win*rhob).sum()); W2t=float((win**2*rhob).sum())*tau**2
            Wb2=float((Wb**2*rhob).sum()); Wbm2=float((Wbm**2*rhob).sum())
            vr=sum(float((0.5*vb[mu]*(rhob+np.roll(rhob,-1,mu))).sum()) for mu in (0,1))
            print(f"{s} {l} {tau:.2f} {k:3d} | {zz/k:.3e} {za/k:.3e} {zsub/k:.3e} {zsuba/k:.3e} {zl/k:.3e} {zu/k:.3e} | {zz/(k*tau**4):.3e} {zl/(k*tau**4):.3e} {zu/(k*tau**4):.3e} | "
                  f"{sumL/k:.3e} {RHS/k:.3e} {maxr:.3e} | {mu0:.3f} {min(musub):.3f} | {Fg/k:.3e} {Fg*tau**2/k:.3e} {W1/k:.3e} {W1*tau**2/k:.3e} {W2t/k:.3e} {Wb2/k:.3e} {Wbm2/k:.3e} {vr/k:.3e} | {dec:.1e} {inv_res:.1e} | {zsub/max(sumL,1e-300):.3f} | {wA/k:.3e} {w0/k:.3e} {wl/k:.3e} {hop/k:.3e} {wu/k:.3e} | {mua:.3f} | {za*4*mua/wA:.3f} {zz*4*mu0/w0:.3f} {zu*4*min(musub)/wu:.3f}",flush=True)
    print(f"   [sample {s} {time.time()-T0:.1f}s]",flush=True)
