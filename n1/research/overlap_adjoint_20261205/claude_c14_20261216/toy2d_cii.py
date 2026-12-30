# 2D U(1) toy for (C*ii).  Overlap/Q/coarse-link code copied from claude_c14_20261216/toy2d_u1.py (PR #600 head 82535a7).
# Half overlap D (Wilson rho=1, antiperiodic time), Q (tree transports, coefficient 1/l), Ubar straight products,
# Dbar = overlap of Ubar on the coarse lattice.  Kt = Q K Q^*, K=-i(D^{-1}-1); D_c^{-1}=s_l+i Kt/l; Dhat=(1+i Kt/l)^{-1};
# Dflat = l D (1+(l-1)D)^{-1} = (1+iK/l)^{-1};  Zflat = Dbar Q - Q Dflat;  Y = Dbar - Dhat;  Lflat = Dflat^{-1} Q^* Dhat.
# Diagnostics: hh=sum_{mu,+-}|(Tbar_mu^{+-}Q-QT_mu^{+-l})Pi|^2, L2=sum_{mu,nu}|(1-T_mu)(1-T_nu)Pi|^2.
# Checks: (T1) k(t) <= #Dbar(t_flat/sqrt(1-d)+eta') + S1/d + |Zflat Pi|^2/((1-d) eta'^2);
#         (T2) #D_c(tau) <= #Dbar(tauhat sqrt(1+z)) + |Y E_S|^2/(z tauhat^2)^2;  identity Y E_S = Zflat Lflat E_S.
# usage: python3 toy2d_cii.py N l seed model amp   (model: free | smooth; amp = target coarse plaquette rms)
import numpy as np, sys, time, warnings
import scipy.linalg as sla
warnings.filterwarnings('ignore')
N=int(sys.argv[1]); l=int(sys.argv[2]); seed=int(sys.argv[3]); model=sys.argv[4]; amp=float(sys.argv[5])
rng=np.random.default_rng(seed)
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); s3=np.diag([1.,-1.]).astype(complex)
gam=[s1,s2]; I2=np.eye(2)
def idx(x0,x1,n): return (x0%n)*n+(x1%n)
def wilson_X(U,n):
    V=n*n; X=np.zeros((2*V,2*V),complex)
    for x0 in range(n):
        for x1 in range(n):
            i=idx(x0,x1,n); X[2*i:2*i+2,2*i:2*i+2]+=(2-1)*I2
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
def blockQ(U,n,l):
    nc=n//l; Q=np.zeros((2*nc*nc,2*n*n),complex)
    for X0 in range(nc):
        for X1 in range(nc):
            r0,r1=l*X0,l*X1; I=idx(X0,X1,nc)
            for k0 in range(l):
                for k1 in range(l):
                    T=1+0j
                    for a in range(k0): T*=U[0][r0+a,r1]
                    for b in range(k1): T*=U[1][r0+k0,r1+b]
                    j=idx(r0+k0,r1+k1,n)
                    Q[2*I:2*I+2,2*j:2*j+2]=T/l*I2
    return Q
def coarseU(U,n,l):
    nc=n//l; Ub=[np.ones((nc,nc),complex),np.ones((nc,nc),complex)]
    for X0 in range(nc):
        for X1 in range(nc):
            for a in range(l):
                Ub[0][X0,X1]*=U[0][l*X0+a,l*X1]; Ub[1][X0,X1]*=U[1][l*X0,l*X1+a]
    return Ub
def plaq(U):
    return U[0]*np.roll(U[1],-1,0)*np.conj(np.roll(U[0],-1,1))*np.conj(U[1])
def smooth_noise(n,xi):
    k=2*np.pi*np.fft.fftfreq(n); K2=k[:,None]**2+k[None,:]**2
    f=np.real(np.fft.ifft2(np.fft.fft2(rng.normal(size=(n,n)))*np.exp(-K2*xi*xi/2)))
    return f/np.sqrt(np.mean(f**2))
XI=4.0
def field(model,amp,n):
    if model=='free': a=[np.zeros((n,n)),np.zeros((n,n))]
    else: a=[smooth_noise(n,XI),smooth_noise(n,XI)]
    g=rng.uniform(0,2*np.pi,(n,n))
    def links(c): return [np.exp(1j*(g+c*a[0]-np.roll(g,-1,0))),np.exp(1j*(g+c*a[1]-np.roll(g,-1,1)))]
    if model=='free': return links(0.0)
    F=a[0]+np.roll(a[1],-1,0)-np.roll(a[0],-1,1)-a[1]            # real plaquette flux (no wrapping)
    Fb=F.reshape(n//l,l,n//l,l).sum((1,3))                      # coarse flux = block sum (Stokes, U(1))
    return links(amp/np.sqrt(np.mean(Fb**2)))
def shift(f,U,mu,sgn):  # f: (n,n,2,k); T_mu f(x)=U_mu(x)f(x+mu), T_mu^* f(x)=conj(U_mu(x-mu)) f(x-mu)
    if sgn>0: return U[mu][:,:,None,None]*np.roll(f,-1,mu)
    return np.roll(np.conj(U[mu])[:,:,None,None]*f,1,mu)
T0=time.time()
n=N; nc=n//l; sl=(1+1/l)/2; nn=2*n*n; ncc=2*nc*nc
U=field(model,amp,n); Us=seam(U,n)
D,hmin=overlap(Us,n)
v,Psi=np.linalg.eigh(0.5*(D+D.conj().T)); v=np.clip(v,0,1)
taus=(0.15,0.2,0.25,0.3,0.35,0.4,0.5)
kmax=int((np.sqrt(v)<=max(taus)/l).sum()); Psi=np.ascontiguousarray(Psi[:,:kmax]); v_all=v
LUD=sla.lu_factor(D)
LUA=sla.lu_factor(np.eye(nn)+(l-1)*D)
Q=blockQ(Us,n,l); Ub=coarseU(Us,n,l)
QDinv=sla.lu_solve(LUD,Q.conj().T,trans=2).conj().T          # Q D^{-1}
Kt=-1j*(QDinv@Q.conj().T-np.eye(ncc)); herr=np.abs(Kt-Kt.conj().T).max(); Kt=0.5*(Kt+Kt.conj().T)
kt,Phi=np.linalg.eigh(Kt); sig_c=1/np.sqrt(sl**2+(kt/l)**2); dhat=1/(1+1j*kt/l); sig_h=np.abs(dhat)
Db,hminb=overlap(Ub,nc); vb=np.clip(np.linalg.eigvalsh(0.5*(Db+Db.conj().T)),0,1); sb=np.sqrt(vb)
pl=np.angle(plaq(U)); plb=np.angle(plaq(Ub))
def nDb(x): return int((sb<=x).sum())
print(f"## model={model} amp={amp} N={n} l={l} seed={seed} xi={XI} |H_W|min fine={hmin:.3f} coarse={hminb:.3f} plaq_rms={np.sqrt(np.mean(pl**2)):.4f} max={np.abs(pl).max():.4f} coarse_plaq_rms={np.sqrt(np.mean(plb**2)):.3f} max={np.abs(plb).max():.3f} |Kt-Kt^*|={herr:.0e}")
print(" tau   t      k #D_c #Db(tau) #Db(tfl) |  S1/k    zz/k      zz/(k tau^2) hh/k      L2/(k t^4) | T1: #Db(tau1)+S1/d+Z-term (d,eta)=(.2,.2);(.2,.05) | kbar  yy/kbar     |Db E_S|/th idres | T2 (z=.3): #Db+Y-term")
for tau in taus:
    t=tau/l; sel=np.sqrt(v_all[:kmax])<=t; k=int(sel.sum()); Pi=Psi[:,sel]
    QPi=Q@Pi; S1=float(np.real(np.vdot(Pi-Q.conj().T@QPi,Pi-Q.conj().T@QPi)))
    DflPi=l*sla.lu_solve(LUA,D@Pi)
    Zf=Db@QPi-Q@DflPi; zz=float(np.real(np.vdot(Zf,Zf)))
    # holonomy intertwining Delta T_mu^{+-} = Tbar_mu^{+-} Q - Q T_mu^{+-l}, second differences L2
    f=Pi.reshape(n,n,2,k); g=QPi.reshape(nc,nc,2,k); hh=0.0; L2=0.0
    for mu in (0,1):
        for sg in (1,-1):
            fl=f
            for _ in range(l): fl=shift(fl,Us,mu,sg)
            dT=shift(g,Ub,mu,sg)-(Q@fl.reshape(nn,k)).reshape(nc,nc,2,k); hh+=float(np.sum(np.abs(dT)**2))
        for nu in (0,1):
            d1=f-shift(f,Us,nu,1); d2=d1-shift(d1,Us,mu,1); L2+=float(np.sum(np.abs(d2)**2))
    tfl=l*t/np.sqrt(1+(l*l-1)*t*t)
    t1=[]
    for d_,e_ in [(0.2,0.2),(0.2,0.05)]:
        ep=e_*l*t; x=tfl/np.sqrt(1-d_)+ep
        t1.append(f"{nDb(x)}+{S1/d_:.2f}+{zz/((1-d_)*ep*ep):.2f}")
    Ssel=sig_c<=tau; kb=int(Ssel.sum()); th=tau/np.sqrt(1+(1-sl**2)*tau**2)
    assert kb==int((sig_h<=th*(1+1e-12)).sum())
    PhS=Phi[:,Ssel]; dS=dhat[Ssel]
    YS=Db@PhS-PhS*dS[None,:]; yy=float(np.real(np.vdot(YS,YS)))
    opn=(np.linalg.norm(Db@PhS,2)/th) if kb>0 else 0.0
    w=Q.conj().T@(PhS*dS[None,:])
    Lf=(sla.lu_solve(LUD,w)+(l-1)*w)/l
    ZL=Db@(Q@Lf)-Q@(l*sla.lu_solve(LUA,D@Lf))
    idres=np.abs(ZL-YS).max() if kb>0 else 0.0
    z=0.3; t2=f"{nDb(th*np.sqrt(1+z))}+{yy/(z*th*th)**2:.2f}"
    kk=max(k,1); kbb=max(kb,1)
    print(f"{tau:5.2f} {t:.4f} {k:3d} {kb:3d} {nDb(tau):4d} {nDb(tfl):4d}     | {S1/kk:.4f} {zz/kk:.3e} {zz/(kk*tau**2):.4f}     {hh/kk:.3e} {L2/(kk*t**4):9.3f} | {' ; '.join(t1)} | {kb:3d} {yy/kbb:.3e}  {opn:.4f}  {idres:.0e} | {t2}")
print(f"   [{time.time()-T0:.1f}s]",flush=True)
