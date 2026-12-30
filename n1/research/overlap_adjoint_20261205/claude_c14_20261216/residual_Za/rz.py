# (R1) toy: 2D U(1), half overlap (Wilson rho=1, antiperiodic time). Own copy/extension of lemma_Z_mean/zmean.py @0eada15.
# Za = D(Ua)Q - Q Dflat, Ua = Ubar m/|m| (aligned coarse field). Exact decomposition (Prop R):
#   Za = (1/2)(Dw(Ua)Q - l Q Dw) + (1/2)Vbar(1-Sbar)Q - (l/2) Q V (1-S) + (l-1) Q D Dflat,  V = 2D-1, S = |H0|, H0 = Dw - 1.
#   Dw(Ua)Q - l Q Dw = sum_mu { Q[a_l(T)+i g_mu b_l(T)] - P^-_mu dTp_mu - P^+_mu dTm_mu },
#   dTp = Tbar^a Q - Q T^l = Tbar^a(1-M)Q - Q T^l (1-P),  M(X+mu) = |m_b| (U(1)).
# usage: python3 rz.py N "l1,l2" seed model amp nsamp [taus]   model: free|flux|smooth|area|perim|intra|intra_rand
import numpy as np, sys, time, warnings
import scipy.linalg as sla
warnings.filterwarnings('ignore')
N=int(sys.argv[1]); LS=[int(a) for a in sys.argv[2].split(',')]; seed=int(sys.argv[3]); model=sys.argv[4]; amp=float(sys.argv[5]); NS=int(sys.argv[6])
TAUS=tuple(float(x) for x in sys.argv[7].split(',')) if len(sys.argv)>7 else (0.2,0.3,0.4,0.5)
rng=np.random.default_rng(seed)
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); gam=[s1,s2]; I2=np.eye(2)
def idx(x0,x1,n): return (x0%n)*n+(x1%n)
def wilson_X(U,n):  # H0 = Dw - 1
    X=np.zeros((2*n*n,2*n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            i=idx(x0,x1,n); X[2*i:2*i+2,2*i:2*i+2]+=I2
            for mu,(d0,d1) in enumerate([(1,0),(0,1)]):
                j=idx(x0+d0,x1+d1,n); u=U[mu][x0,x1]
                X[2*i:2*i+2,2*j:2*j+2]+=-0.5*(I2-gam[mu])*u
                X[2*j:2*j+2,2*i:2*i+2]+=-0.5*(I2+gam[mu])*np.conj(u)
    return X
def overlap(U,n,wantS=False):
    X=wilson_X(U,n); sgn=np.tile([1.,-1.],n*n)
    H=sgn[:,None]*X
    w,Z=np.linalg.eigh(H); hmin=np.min(np.abs(w)); del H
    Sg=(Z*np.sign(w))@Z.conj().T
    S=(Z*np.abs(w))@Z.conj().T if wantS else None; del Z
    D=0.5*sgn[:,None]*Sg; del Sg
    D[np.diag_indices_from(D)]+=0.5
    return D,hmin,S,X
def seam(U,n):
    U=[u.copy() for u in U]; U[0][n-1,:]*=-1; return U
def tree(U,n,l):
    T=np.ones((n,n),complex)
    for x0 in range(n):
        for x1 in range(n):
            r0,r1=(x0//l)*l,(x1//l)*l; t=1+0j
            for a in range(r0,x0): t*=U[0][a,r1]
            for b in range(r1,x1): t*=U[1][x0,b]
            T[x0,x1]=t
    return T
def blockQ(T,n,l):
    nc=n//l; Q=np.zeros((2*nc*nc,2*n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            I=idx(x0//l,x1//l,nc); j=idx(x0,x1,n); Q[2*I:2*I+2,2*j:2*j+2]=T[x0,x1]/l*I2
    return Q
def coarseU(U,n,l):
    nc=n//l; Ub=[np.ones((nc,nc),complex),np.ones((nc,nc),complex)]
    for X0 in range(nc):
        for X1 in range(nc):
            for a in range(l):
                Ub[0][X0,X1]*=U[0][l*X0+a,l*X1]; Ub[1][X0,X1]*=U[1][l*X0,l*X1+a]
    return Ub
def lassos(U,T,n,l):  # g_mu(y) * Ubar(X): returns per (mu,X) the array of T(y)U^(l)(y)conj(T(y')) over y in B(X)
    nc=n//l; G=[np.zeros((nc,nc,l*l),complex),np.zeros((nc,nc,l*l),complex)]
    for x0 in range(n):
        for x1 in range(n):
            for mu in (0,1):
                p=1+0j; y=[x0,x1]
                for a in range(l):
                    p*=U[mu][y[0]%n,y[1]%n]; y[mu]+=1
                G[mu][x0//l,x1//l,(x0%l)*l+(x1%l)]=T[x0,x1]*p*np.conj(T[y[0]%n,y[1]%n])
    return G
def applyT(U,n,mu,f,power=1):  # (T_mu f)(x) = U_mu(x) f(x+mu), applied 'power' times; f: (2n^2, k)
    k=f.shape[1]; g=f.reshape(n,n,2,k)
    for _ in range(power): g=U[mu][:,:,None,None]*np.roll(g,-1,mu)
    return g.reshape(2*n*n,k)
def plaq(U):
    return U[0]*np.roll(U[1],-1,0)*np.conj(np.roll(U[0],-1,1))*np.conj(U[1])
def smooth_noise(n,xi):
    k=2*np.pi*np.fft.fftfreq(n); K2=k[:,None]**2+k[None,:]**2
    f=np.real(np.fft.ifft2(np.fft.fft2(rng.normal(size=(n,n)))*np.exp(-K2*xi*xi/2)))
    return f/np.sqrt(np.mean(f**2))
def field(model,amp,n):
    z=np.zeros((n,n))
    if model in('free','flux'): a=[z,z.copy()]
    elif model=='smooth': a=[smooth_noise(n,4.0),smooth_noise(n,4.0)]
    elif model=='perim': a=[rng.normal(0,amp,(n,n)),rng.normal(0,amp,(n,n))]
    elif model=='area':
        F=rng.normal(0,amp,(n,n)); F-=F.mean(0,keepdims=True)
        a1=np.zeros((n,n)); a1[1:,:]=np.cumsum(F,0)[:-1,:]; a=[z,a1]
    elif model in ('intra','intra_rand'):
        # l0-periodic A_0(x0 mod l0, x1 mod l0) with zero sum over x0 in each period; A_1 = 0. All loops whose x0-runs
        # have length divisible by l0 (all lassos C_y, coarse plaquettes) are trivial for l = l0.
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
T0=time.time(); n=N; nn=2*n*n
print(f"## model={model} amp={amp} N={n} ls={LS} seed={seed} nsamp={NS} taus={TAUS}")
print("# s l tau k | za/k za/(k tau^4) | eps2rho/k vrho/k ws1/k S1/k Wf2s1/k Wf2rho/k Wbar2rho/k | ZW ZSb ZS ZDD ZS+ZDD /k | dec_res | dT: lhs/k rhs_w.s1/k M-term/k | maxeps maxv | rmsfine rmscoarse | tau^2 sum win^2 rhobar /k")
for s in range(NS):
    U=field(model,amp,n); Us=seam(U,n)
    D,hmin,S,H0=overlap(Us,n,wantS=True)
    v,Psi=np.linalg.eigh(0.5*(D+D.conj().T)); v=np.clip(v,0,1)
    ch=np.abs(1-plaq(U)); Wf=np.maximum.reduce([ch,np.roll(ch,1,0),np.roll(ch,1,1),np.roll(np.roll(ch,1,0),1,1)])
    tmax=max(TAUS)/min(LS); kmax=int((np.sqrt(v)<=tmax).sum()); Psi=np.ascontiguousarray(Psi[:,:kmax]); vv=v[:kmax]; del v
    Vf=2*D-np.eye(nn); DW=H0+np.eye(nn); del H0
    for l in LS:
        nc=n//l; ncc=2*nc*nc
        T=tree(Us,n,l); Q=blockQ(T,n,l); Ub=coarseU(Us,n,l); G=lassos(Us,T,n,l)
        m=[G[mu].mean(2)/Ub[mu] for mu in (0,1)]           # m_b (U(1)): Ua_avg = Ubar m
        Ua=[Ub[mu]*m[mu]/np.abs(m[mu]) for mu in (0,1)]
        eps=[np.abs(1-m[mu]/np.abs(m[mu])) for mu in (0,1)]  # = ||Ubar - Ua|| (U(1))
        vb=[2*(1-np.abs(m[mu])) for mu in (0,1)]             # within-block spread v_b = avg|V_b - g_b(y)|^2 (exact)
        Da,_,Sa,H0a=overlap(Ua,nc,wantS=True); Va=2*Da-np.eye(ncc); DWa=H0a+np.eye(ncc); del H0a
        plb=np.abs(1-plaq(Ua)); Wb=np.maximum.reduce([plb,np.roll(plb,1,0),np.roll(plb,1,1),np.roll(np.roll(plb,1,0),1,1)])
        LUA=sla.lu_factor(np.eye(nn)+(l-1)*D)
        for tau in TAUS:
            t=tau/l; sel=np.sqrt(vv)<=t; k=int(sel.sum())
            if k==0: continue
            Pi=Psi[:,sel]; QPi=Q@Pi; R1P=Pi-Q.conj().T@QPi; S1=hs(R1P)
            Dfl=l*sla.lu_solve(LUA,D@Pi); QD=Q@Dfl
            Za=Da@QPi-QD; za=hs(Za)
            ZW=0.5*(DWa@QPi-l*(Q@(DW@Pi))); ZSb=0.5*(Va@((np.eye(ncc)-Sa)@QPi)); ZS=-0.5*l*(Q@(Vf@(Pi-S@Pi))); ZDD=(l-1)*(Q@(D@Dfl))
            res=np.abs(ZW+ZSb+ZS+ZDD-Za).max()
            rhob=(np.abs(QPi)**2).sum(1).reshape(nc*nc,2).sum(1).reshape(nc,nc)
            rho=(np.abs(Pi)**2).sum(1).reshape(n*n,2).sum(1).reshape(n,n)
            s1f=(np.abs(R1P)**2).sum(1).reshape(n*n,2).sum(1).reshape(n,n)
            s1b=s1f.reshape(nc,l,nc,l).sum((1,3))
            # first-order coarse mismatch weight sum_b eps_b^2 rho(X_b) (both endpoints averaged), within-block spread
            e2r=sum(float((0.5*eps[mu]**2*(rhob+np.roll(rhob,-1,mu))).sum()) for mu in (0,1))
            vr=sum(float((0.5*vb[mu]*(rhob+np.roll(rhob,-1,mu))).sum()) for mu in (0,1))
            ws1=sum(float((vb[mu]*np.roll(s1b,-1,mu)).sum()+(vb[mu]*s1b).sum()) for mu in (0,1))
            # hopping mismatch check (mu=0): dTp = Tbar Q - Q T^l = Tbar(1-M)Q - Q T^l(1-P)
            lhs=0; rhs=0; mt=0
            for mu in (0,1):
                dTp=applyT(Ua,nc,mu,QPi)-Q@applyT(Us,n,mu,Pi,l)
                Mv=np.repeat(np.roll(np.abs(m[mu]),1,mu).reshape(-1),2)
                alt=applyT(Ua,nc,mu,(1-Mv)[:,None]*QPi)-Q@applyT(Us,n,mu,R1P,l)
                res=max(res,np.abs(dTp-alt).max())
                lhs+=hs(Q@applyT(Us,n,mu,R1P,l)); rhs+=float((vb[mu]*np.roll(s1b,-1,mu)).sum()); mt+=hs((1-Mv)[:,None]*QPi)
            win=(np.abs(1-plaq(U))**2).reshape(nc,l,nc,l).mean((1,3)); Win=float((win**2*rhob).sum())*tau**2
            Wf2s1=float((Wf**2*s1f).sum()); Wf2r=float((Wf**2*rho).sum()); Wb2r=float((Wb**2*rhob).sum())
            print(f"{s} {l} {tau:.2f} {k:3d} | {za/k:.3e} {za/(k*tau**4):.3e} | {e2r/k:.3e} {vr/k:.3e} {ws1/k:.3e} {S1/k:.3e} {Wf2s1/k:.3e} {Wf2r/k:.3e} {Wb2r/k:.3e} | {hs(ZW)/k:.2e} {hs(ZSb)/k:.2e} {hs(ZS)/k:.2e} {hs(ZDD)/k:.2e} {hs(ZS+ZDD)/k:.2e} | {res:.1e} | {lhs/k:.3e} {rhs/k:.3e} {mt/k:.3e} | {max(e.max() for e in eps):.2e} {max(x.max() for x in vb):.2e} | {np.sqrt(np.mean(np.angle(plaq(U))**2)):.4f} {np.sqrt(np.mean(np.angle(plaq(Ub))**2)):.4f} | {Win/k:.3e}",flush=True)
        del LUA
    print(f"   [sample {s} {time.time()-T0:.1f}s]",flush=True)
