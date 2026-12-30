# 2D U(1) toy for in-mean Lemma Z.  Own code (conventions of claude_c14_20261216/toy2d_cii.py @afad6fb).
# D = half overlap (Wilson rho=1, antiperiodic time), Q tree transports coefficient 1/l, Ubar straight products,
# Uavg_mu(X) = polar part of (Q T_mu^l Q^*)(X,X+mu) (block-averaged transport), dA = arg(Uavg/Ubar).
# Zf = D(Ubar)Q - Q Dflat,  Za = D(Uavg)Q - Q Dflat,  ZG = D(Ubar)GQ - GQ Dflat (G=e^{i chi}, grad chi = LSQ fit of dA).
# usage: python3 zmean.py N "l1,l2" seed model amp nsamp   model: free|flux|smooth|area|perim
import numpy as np, sys, time, warnings
import scipy.linalg as sla
warnings.filterwarnings('ignore')
N=int(sys.argv[1]); LS=[int(a) for a in sys.argv[2].split(',')]; seed=int(sys.argv[3]); model=sys.argv[4]; amp=float(sys.argv[5]); NS=int(sys.argv[6])
rng=np.random.default_rng(seed)
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); gam=[s1,s2]; I2=np.eye(2)
def idx(x0,x1,n): return (x0%n)*n+(x1%n)
def wilson_X(U,n):
    X=np.zeros((2*n*n,2*n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            i=idx(x0,x1,n); X[2*i:2*i+2,2*i:2*i+2]+=I2
            for mu,(d0,d1) in enumerate([(1,0),(0,1)]):
                j=idx(x0+d0,x1+d1,n); u=U[mu][x0,x1]
                X[2*i:2*i+2,2*j:2*j+2]+=-0.5*(I2-gam[mu])*u
                X[2*j:2*j+2,2*i:2*i+2]+=-0.5*(I2+gam[mu])*np.conj(u)
    return X
def overlap(U,n):
    X=wilson_X(U,n); sgn=np.tile([1.,-1.],n*n)
    H=sgn[:,None]*X; del X
    w,Z=np.linalg.eigh(H); hmin=np.min(np.abs(w)); del H
    S=(Z*np.sign(w))@Z.conj().T; del Z
    D=0.5*sgn[:,None]*S; del S
    D[np.diag_indices_from(D)]+=0.5; return D,hmin
def seam(U,n):
    U=[u.copy() for u in U]; U[0][n-1,:]*=-1; return U
def tree(U,n,l):  # T[y] = transport root->y (product along 0 then 1), per fine site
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
def avgU(U,T,n,l):  # (Q T_mu^l Q^*)(X,X+mu) = l^-2 sum_y T(y) U^(l)_mu(y) conj(T(y+l mu))
    nc=n//l; Ua=[np.zeros((nc,nc),complex),np.zeros((nc,nc),complex)]
    for x0 in range(n):
        for x1 in range(n):
            for mu in (0,1):
                p=1+0j; y=[x0,x1]
                for a in range(l):
                    p*=U[mu][y[0]%n,y[1]%n]; y[mu]+=1
                Ua[mu][x0//l,x1//l]+=T[x0,x1]*p*np.conj(T[y[0]%n,y[1]%n])/l**2
    return Ua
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
    if model=='flux':   # uniform flux, amp = number of flux units
        F=2*np.pi*amp/n**2; x0=np.arange(n)[:,None]*np.ones((1,n)); x1=np.ones((n,1))*np.arange(n)[None,:]
        a=[np.where(x0==n-1,-F*n*x1,0.0),F*x0]
    g=rng.uniform(0,2*np.pi,(n,n))
    def links(c): return [np.exp(1j*(g+c*a[0]-np.roll(g,-1,0))),np.exp(1j*(g+c*a[1]-np.roll(g,-1,1)))]
    if model=='smooth':
        F=a[0]+np.roll(a[1],-1,0)-np.roll(a[0],-1,1)-a[1]; l=LS[0]
        Fb=F.reshape(n//l,l,n//l,l).sum((1,3)); return links(amp/np.sqrt(np.mean(Fb**2)))
    return links(1.0)
def lsq_chi(dA,nc):  # minimize sum_mu |chi(X+mu)-chi(X)-dA_mu(X)|^2 on periodic nc^2
    k=2*np.pi*np.fft.fftfreq(nc); e0=np.exp(1j*k)[:,None]*np.ones((1,nc)); e1=np.ones((nc,1))*np.exp(1j*k)[None,:]
    num=np.conj(e0-1)*np.fft.fft2(dA[0])+np.conj(e1-1)*np.fft.fft2(dA[1]); den=np.abs(e0-1)**2+np.abs(e1-1)**2
    den[0,0]=1; num[0,0]=0; return np.real(np.fft.ifft2(num/den))
TAUS=(0.2,0.3,0.4,0.5)
T0=time.time()
n=N; nn=2*n*n
print(f"## model={model} amp={amp} N={n} ls={LS} seed={seed} nsamp={NS}")
print("# s l tau k | S1/k zz/k za/k zG/k z1/k | Om/k kap Wf/k | e2abs/k e2pos/k ea2pos/k | rms: fineplaq coarseplaq dA | logdet")
for s in range(NS):
    U=field(model,amp,n); Us=seam(U,n)
    D,hmin=overlap(Us,n)
    v,Psi=np.linalg.eigh(0.5*(D+D.conj().T)); v=np.clip(v,0,1); logdet=0.5*np.sum(np.log(np.maximum(v,1e-300)))
    pl=np.angle(plaq(U))
    # fine roughness weight W_f(x)=max chord of the 4 plaquettes containing x (2D, radius 1)
    ch=np.abs(1-plaq(U)); Wf=np.maximum.reduce([ch,np.roll(ch,1,0),np.roll(ch,1,1),np.roll(np.roll(ch,1,0),1,1)])
    tmax=max(TAUS)/min(LS); kmax=int((np.sqrt(v)<=tmax).sum()); Psi=np.ascontiguousarray(Psi[:,:kmax]); vv=v[:kmax]
    for l in LS:
        nc=n//l; ncc=2*nc*nc
        T=tree(Us,n,l); Q=blockQ(T,n,l); Ub=coarseU(Us,n,l); Ua=avgU(Us,T,n,l)
        Uan=[u/np.abs(u) for u in Ua]
        dA=[np.angle(Uan[m]/Ub[m]) for m in (0,1)]
        Db,_=overlap(Ub,nc); Da,_=overlap(Uan,nc)
        chi=lsq_chi(dA,nc); Gd=np.repeat(np.exp(1j*chi).reshape(-1),2)
        plb=np.angle(plaq(Ub))
        # omega(X)=1/4 sum_mu (|dA_mu(X)|^2+|dA_mu(X-mu)|^2)/2
        om=0.125*sum(dA[m]**2+np.roll(dA[m],1,m)**2 for m in (0,1))
        LUA=sla.lu_factor(np.eye(nn)+(l-1)*D)
        for tau in TAUS:
            t=tau/l; sel=np.sqrt(vv)<=t; k=int(sel.sum())
            if k==0: continue
            Pi=Psi[:,sel]; QPi=Q@Pi; S1=float(np.real(np.vdot(Pi-Q.conj().T@QPi,Pi-Q.conj().T@QPi)))
            DflPi=l*sla.lu_solve(LUA,D@Pi); QD=Q@DflPi
            Zf=Db@QPi-QD; Za=Da@QPi-QD; ZG=Db@(Gd[:,None]*QPi)-Gd[:,None]*QD
            zz=np.vdot(Zf,Zf).real; za=np.vdot(Za,Za).real; zg=np.vdot(ZG,ZG).real; Z1=Zf-Za; z1=np.vdot(Z1,Z1).real
            rhob=(np.abs(QPi)**2).sum(1).reshape(nc*nc,2).sum(1).reshape(nc,nc)
            Om=float((om*rhob).sum()); kap=Om/(om.mean()*rhob.sum())
            rho=(np.abs(Pi)**2).sum(1).reshape(n*n,2).sum(1).reshape(n,n); Wfs=float((Wf**2*rho).sum())
            E2=Pi.conj().T@(Q.conj().T@Zf); E2=0.5*(E2+E2.conj().T); e=np.linalg.eigvalsh(E2)
            Ea=Pi.conj().T@(Q.conj().T@Za); Ea=0.5*(Ea+Ea.conj().T); ea=np.linalg.eigvalsh(Ea)
            print(f"{s} {l} {tau:.2f} {k:3d} | {S1/k:.4f} {zz/k:.3e} {za/k:.3e} {zg/k:.3e} {z1/k:.3e} | {Om/k:.3e} {kap:.3f} {Wfs/k:.3e} | {np.abs(e).sum()/k:.3e} {e[e>0].sum()/k:.3e} {ea[ea>0].sum()/k:.3e} | {np.sqrt(np.mean(pl**2)):.4f} {np.sqrt(np.mean(plb**2)):.4f} {np.sqrt(np.mean(dA[0]**2+dA[1]**2)/2):.4f} | {logdet:.3f}",flush=True)
        del LUA
    print(f"   [sample {s} {time.time()-T0:.1f}s]",flush=True)
