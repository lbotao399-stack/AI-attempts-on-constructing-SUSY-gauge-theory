# 2D U(1) overlap toy (kernel of toy2d_u1.py): one-link fiber comparison of p0=|det D|.
# For link e, fiber U_e -> U_e e^{i th}, pure-gauge fiber law pi(th) ~ exp(beta*sum_{p in e} cos theta_p).
# Reports: log Phi = log[max_th p0 / E_pi p0]; exact pointwise log-ratio max_{th,th'} log p0(th)/p0(th');
# Carleman bound B1(th,th') = 1/2|tr X| + 1/4||X||_2^2, trace bound B2 = 1/2||X||_1, X = D(th')^{-1}(D(th)-D(th'));
# local Green G_e(th') = sum_{x in ball r=2 of e} tr (D*D)^{-1}(x,x); lambda_min; V*max_x|phi_min(x)|^2.
import sys, importlib.util, numpy as np
spec=importlib.util.spec_from_file_location('t',sys.argv[1]); t=importlib.util.module_from_spec(spec)
sys.argv=[sys.argv[0]]+sys.argv[2:]; spec.loader.exec_module(t)
n=int(sys.argv[1]); beta=float(sys.argv[2]); K=int(sys.argv[3])
rng=np.random.default_rng(5); t.rng=rng
V=n*n; ths=np.linspace(-np.pi,np.pi,K,endpoint=False)
def Dof(U): D,_=t.overlap(t.seam(U,n),n); return D
def ball(x0,x1,r):
    s=[]
    for a in range(-r,r+2):
        for b in range(-r,r+2):
            s+= [2*t.idx(x0+a,x1+b,n),2*t.idx(x0+a,x1+b,n)+1]
    return np.array(sorted(set(s)))
def study(name,U,mu,x0,x1):
    Ds=[];pw=[]
    for th in ths:
        W=[u.copy() for u in U]; W[mu][x0,x1]*=np.exp(1j*th); Ds.append(Dof(W))
        P=t.plaq(W); ang=np.angle(P)
        pw.append(np.cos(ang[x0,x1])+np.cos(ang[(x0-(1-mu))%n,(x1-mu)%n]))
    pw=np.array(pw); pi=np.exp(beta*(pw-pw.max())); pi/=pi.sum()
    sv=[np.linalg.svd(D,compute_uv=False) for D in Ds]
    lp=np.array([0.5*np.sum(np.log(s)) for s in sv])  # log p0, p0:=|det D|^{1/2} (Majorana-like)
    lam=np.array([s.min() for s in sv])
    m=lp.max(); logPhi=m-np.log(np.sum(pi*np.exp(lp-m))) - 0.0
    logPhi=(lp.max()-m)-np.log(np.sum(pi*np.exp(lp-m)))
    B=ball(x0,x1,2); G=[];B1=np.zeros((K,K));B2=np.zeros((K,K))
    for j,Dp in enumerate(Ds):
        Di=np.linalg.inv(Dp); Gm=Di@Di.conj().T; G.append(np.real(np.trace(Gm[np.ix_(B,B)])))
        for i,D in enumerate(Ds):
            X=Di@(D-Dp); s=np.linalg.svd(X,compute_uv=False)
            B1[i,j]=0.5*abs(np.trace(X))+0.25*np.sum(s**2); B2[i,j]=0.5*np.sum(s)
    G=np.array(G); R=lp[:,None]-lp[None,:]
    w,Z=np.linalg.eigh(Ds[0].conj().T@Ds[0]); ph=Z[:,0]; deloc=V*np.max(np.abs(ph[0::2])**2+np.abs(ph[1::2])**2)
    # Jensen-type bounds on log Phi: exp(E_pi max_i B(i,j))
    EB1=np.sum(pi*B1.max(0)); EB2=np.sum(pi*B2.max(0))
    print(f"{name:10s} e=({mu},{x0},{x1}) lam_min[min,max]=[{lam.min():.2e},{lam.max():.2e}] V|phi_min|^2_inf={deloc:6.2f} "
          f"logPhi={logPhi:7.3f} maxR={R.max():7.3f} max(B1)={B1.max():9.3e} E_pi maxB1={EB1:9.3e} E_pi maxB2={EB2:9.3e} "
          f"E_pi G={np.sum(pi*G):9.3e} max G={G.max():9.3e}", flush=True)
    assert np.all(R<=B2+1e-9) and np.all(R<=B1+1e-9)
for name,model,sig in [('free',  'free',0.0),('perim.2','perim',0.2),('perim.5','perim',0.5),('area.3','area',0.3),('area.6','area',0.6)]:
    U=t.field(model,sig,n)
    for (mu,x0,x1) in [(0,0,0),(1,n//2,n//3)]:
        study(name,U,mu,x0,x1)
