# 2D U(1) toy: half overlap D (Wilson kernel rho=1, antiperiodic time), exact-RG coarse operator
# D_c=(s_l + i l^{-1} Q K Q^*)^{-1}, K=-i(D^{-1}-1); overlap Dbar on straight-product coarse field.
# Checks: (a) interlacing rank Pi_{l t}(D_c) <= rank Pi_{t+}(D); (b) exact identity of Prop 4;
# (c) bracket rank Pi_t(D) <= rank Pi_{tau_theta}(D_c) + S1 + theta^-2 Gamma^2; (d) S1/k, S2/k vs (l t)^2;
# (e) counts of D, D_c, Dbar(Ubar).
import numpy as np, sys, time, warnings
import scipy.linalg as sla
warnings.filterwarnings('ignore')
N=int(sys.argv[1]) if len(sys.argv)>1 else 36
l=int(sys.argv[2]) if len(sys.argv)>2 else 3
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 7)
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); s3=np.diag([1.,-1.]).astype(complex)
gam=[s1,s2]; g5=s3; I2=np.eye(2)
def idx(x0,x1,n): return (x0%n)*n+(x1%n)
def wilson_X(U,n):  # U[mu] (n,n) phases incl. seam sign in U[0]; returns X=D_W-1 dense (2n^2)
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
def blockQ(U,n,l):  # Q: coarse x fine, tree: move along dir1 to k1=0 then dir0 to k0=0
    nc=n//l; Q=np.zeros((2*nc*nc,2*n*n),complex)
    for X0 in range(nc):
        for X1 in range(nc):
            r0,r1=l*X0,l*X1; I=idx(X0,X1,nc)
            for k0 in range(l):
                for k1 in range(l):
                    # transport root <- x: path root->(r0+k0,r1) along 0, then -> x along 1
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
def field(model,sig,n):
    if model=='free': a=[np.zeros((n,n)),np.zeros((n,n))]
    elif model=='perim': a=[rng.normal(0,sig,(n,n)),rng.normal(0,sig,(n,n))]
    elif model=='area':
        F=rng.normal(0,sig,(n,n)); F-=F.mean(0,keepdims=True)
        a1=np.zeros((n,n)); a1[1:,:]=np.cumsum(F,0)[:-1,:]; a=[np.zeros((n,n)),a1]
    g=rng.uniform(0,2*np.pi,(n,n))  # random gauge transform
    U0=np.exp(1j*(g+a[0]-np.roll(g,-1,0))); U1=np.exp(1j*(g+a[1]-np.roll(g,-1,1)))
    return [U0,U1]
def plaq(U):
    return U[0]*np.roll(U[1],-1,0)*np.conj(np.roll(U[0],-1,1))*np.conj(U[1])
def run(model,sig,taus=(0.12,0.16,0.2,0.25,0.3,0.4),thetas=(0.2,0.5)):
    n=N; nc=n//l; sl=(1+1/l)/2; nn=2*n*n; ncc=2*nc*nc
    U=field(model,sig,n); Us=seam(U,n)
    D,hmin=overlap(Us,n)
    v,Psi=np.linalg.eigh(0.5*(D+D.conj().T)); v=np.clip(v,0,1)
    LU=sla.lu_factor(np.eye(nn)-D)
    Q=blockQ(Us,n,l); Ub=coarseU(Us,n,l)
    QDinv=np.linalg.solve(D.conj().T,Q.conj().T).conj().T        # Q D^{-1}
    Kt=-1j*(QDinv@Q.conj().T-np.eye(ncc)); Kt=0.5*(Kt+Kt.conj().T)
    kt,Phi=np.linalg.eigh(Kt); sig_c=1/np.sqrt(sl**2+(kt/l)**2)
    Db,hminb=overlap(Ub,nc); vb=np.clip(np.linalg.eigvalsh(0.5*(Db+Db.conj().T)),0,1)
    pl=np.angle(plaq(U)); plb=np.angle(plaq(Ub))
    print(f"## model={model} sig={sig} N={n} l={l} |H_W|min fine={hmin:.3f} coarse={hminb:.3f} plaq_rms={np.sqrt(np.mean(pl**2)):.3f} coarse_plaq_rms={np.sqrt(np.mean(plb**2)):.3f}")
    print(" tau   t      k=#D  #D_c  #Dbar  #D(t+)  interl  S1/k  (l^2-1)t^2/6  G2/k   S2/k  id_err  bracket(th=.2,.5)")
    for tau in taus:
        t=tau/l; sel=np.sqrt(v)<=t; k=int(sel.sum()); Pi=Psi[:,sel]
        ncnt=int((sig_c<=tau).sum()); nb=int((np.sqrt(vb)<=tau).sum())
        tp=t/np.sqrt(1-(l-1)*(l+3)*t*t/4); kp=int((np.sqrt(v)<=tp).sum())
        QPi=Q@Pi; R=Pi-Q.conj().T@QPi; S1=float(np.real(np.vdot(R,R)))
        DPi=D@Pi; M=sla.lu_solve(LU,DPi)
        G=QDinv@(M-Q.conj().T@(Q@M)); G2=float(np.real(np.vdot(G,G)))
        C=QDinv@(DPi-Q.conj().T@(Q@DPi)); S2=float(np.real(np.vdot(C,C)))   # ||Q D^{-1}(1-P) D Pi||^2 = ||Q D^{-1}[D,P]Pi||^2
        # exact identity, same threshold A: Ebar=1{|kt|>=A}, A=a(t)
        A=np.sqrt(1/t**2-1); E=np.abs(kt)>=A
        PhE=Phi[:,E]; PhN=Phi[:,~E]
        lk=np.linalg.norm(PhN.conj().T@QPi)**2
        Pc=Psi[:,~sel]; lo=np.linalg.norm(PhE.conj().T@(Q@Pc))**2
        iderr=(k-int(E.sum()))-(S1+lk-lo)
        br=[]
        for th in thetas:
            tauth=1/np.sqrt(sl**2+(1-th)**2*(1/t**2-1)/l**2)
            br.append(f"{k}<={int((sig_c<=tauth).sum())}+{S1:.2f}+{G2/th**2:.2f}")
        kk=max(k,1)
        print(f"{tau:5.2f} {t:.4f} {k:5d} {ncnt:5d} {nb:5d} {kp:6d}   {'ok' if ncnt<=kp else 'FAIL'}  {S1/kk:.4f} {(l*l-1)*t*t/6:.4f}  {G2/kk:.4f} {S2/kk:.5f} {iderr:+.1e}  {' ; '.join(br)}")
if __name__=="__main__":
    import itertools
    model=sys.argv[4]; sig=float(sys.argv[5])
    taus=(0.15,0.2,0.25,0.3,0.35,0.4,0.5)
    t0=time.time(); run(model,sig,taus=taus); print(f"   [{time.time()-t0:.1f}s]",flush=True)
