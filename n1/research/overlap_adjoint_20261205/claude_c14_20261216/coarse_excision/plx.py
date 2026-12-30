# Prop L'_X (spectral excision) vs Prop L' with the actual gap, 2D U(1), periodic L x L.
# Field: lump with centre-plaquette flux f, eight neighbours -f/8 (minimal-norm link angles, lstsq), common noise s0, random gauge.
# U  = field(f*-df) ; U' = field(f*+df) * exp(i noise s1)  (f* = argmin |eig H| scan)  -> low mode of H crosses 0 between U, U'.
import sys, os, numpy as np, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
t0=time.time()
L=int(sys.argv[1]); s0=float(sys.argv[2]); s1=float(sys.argv[3]); df=float(sys.argv[4]); seed=int(sys.argv[5]); kfree=int(sys.argv[6])
rng=np.random.default_rng(seed); d=2; V=L*L; nc=1; mu1=2**-0.5
X=coords(L,d)
# curl matrix: plaquette p(x) = A0(x)+A1(x+0)-A0(x+1)-A1(x)
Cm=np.zeros((V,2*V))
for i,x in enumerate(X):
    y=x.copy(); y[0]+=1; z=x.copy(); z[1]+=1
    Cm[i,2*i+0]+=1; Cm[i,2*idx(y,L)+1]+=1; Cm[i,2*idx(z,L)+0]-=1; Cm[i,2*i+1]-=1
c0=np.array([L//2,L//2]); nb=[idx(c0+np.array([a,b]),L) for a in (-1,0,1) for b in (-1,0,1) if (a,b)!=(0,0)]
def Aof(f):
    th=np.zeros(V); th[idx(c0,L)]=f; th[nb]=-f/8
    return np.linalg.lstsq(Cm,th,rcond=None)[0]
noise=rng.normal(0,s0,2*V); gauge=rng.uniform(0,2*np.pi,V)
def links_of(A):
    lk=[]
    for i,x in enumerate(X):
        row=[]
        for mu in range(2):
            y=x.copy(); y[mu]+=1
            row.append(np.array([[np.exp(1j*(A[2*i+mu]+gauge[i]-gauge[idx(y,L)]))]]))
        lk.append(row)
    return lk
def Hof(A):
    H,C,ns=kernel(links_of(A),L,d,nc); return H,C
fs=np.linspace(0.5,2*np.pi-0.5,60); m=[]
for f in fs:
    H,_=Hof(Aof(f)+noise); m.append(np.abs(np.linalg.eigvalsh(H)).min())
j=int(np.argmin(m)); a_,b_=fs[max(j-1,0)],fs[min(j+1,len(fs)-1)]
for _ in range(40):
    x1=a_+(b_-a_)/3; x2=b_-(b_-a_)/3
    g1=np.abs(np.linalg.eigvalsh(Hof(Aof(x1)+noise)[0])).min(); g2=np.abs(np.linalg.eigvalsh(Hof(Aof(x2)+noise)[0])).min()
    if g1<g2: b_=x2
    else: a_=x1
fstar=(a_+b_)/2
print('L=%d s0=%.3f s1=%.3f df=%.4g seed=%d: f*=%.5f  min|eig H(f*)|=%.2e'%(L,s0,s1,df,seed,fstar,np.abs(np.linalg.eigvalsh(Hof(Aof(fstar)+noise)[0])).min()))
A=Aof(fstar-df)+noise; Ap=Aof(fstar+df)+noise+rng.normal(0,s1,2*V)
H,C=Hof(A); Hp,_=Hof(Ap)
e,v=np.linalg.eigh(H); ep,vp=np.linalg.eigh(Hp)
S=(v*np.sign(e))@v.conj().T; Sp=(vp*np.sign(ep))@vp.conj().T
dD=0.5*C@(S-Sp)
# eps_b and 1_b
eps=np.abs(np.exp(1j*A)-np.exp(1j*Ap))  # gauge phases identical in U and U'
ns=2; n=V*ns
def oneb(i,mu):
    x=X[i].copy(); y=x.copy(); y[mu]+=1; j=idx(y,L)
    return [i*ns+s for s in range(ns)]+[j*ns+s for s in range(ns)]
bl=[(i,mu) for i in range(V) for mu in range(2)]
w1,om=omega_site(links_of(A),L,d,nc); w1p,omp=omega_site(links_of(Ap),L,d,nc)
mu=np.abs(e).min(); mup=np.abs(ep).min()
N=int(np.sum(np.abs(e)<mu1)); Np=int(np.sum(np.abs(ep)<mu1))
Nb=ns*int(np.sum(3*w1>1-mu1**2)); Nbp=ns*int(np.sum(3*w1p>1-mu1**2))
print("low eig H:",np.round(np.sort(e[np.argsort(np.abs(e))[:4]]),5)," H':",np.round(np.sort(ep[np.argsort(np.abs(ep))[:4]]),5))
print('mu=%.3e mu\'=%.3e  sgn flip of lowest mode: %s  N(mu1)=%d N\'=%d  local bounds %d %d  max eps=%.3f  sum eps^2=%.4f  max omega_p=%.3f'%(
    mu,mup,np.sign(e[np.argmin(np.abs(e))])!=np.sign(ep[np.argmin(np.abs(ep))]),N,Np,Nb,Nbp,eps.max(),np.sum(eps**2),max(om.max(),omp.max())))
def rho(lam,vv,P):
    Pe=vv.conj().T@P@vv
    K=np.where(np.outer(lam,lam)>0,2*np.pi/(np.abs(lam)[:,None]+np.abs(lam)[None,:]),0.0)
    Nm=vv@(Pe*K)@vv.conj().T
    return np.array([np.trace(Nm[np.ix_(ib,ib)]).real for ib in [oneb(i,mu_) for (i,mu_) in bl]]), Nm
# P choices
Dp=0.5*(np.eye(n)+C@Sp); sv,U_=np.linalg.eigh(Dp.conj().T@Dp)
Pl=U_[:,:12]@U_[:,:12].conj().T   # 12 lowest modes of D(U')
# free low modes (delocalised proxy for Q Pi Q*)
lk0=[[np.array([[np.exp(1j*(gauge[i]-gauge[idx(X[i]+np.eye(2,dtype=int)[mu_],L)]))]]) for mu_ in range(2)] for i in range(V)]
H0,_,_=kernel(lk0,L,d,nc); e0,v0=np.linalg.eigh(H0); D0=0.5*(np.eye(n)+C@((v0*np.sign(e0))@v0.conj().T))
s0v,U0=np.linalg.eigh(D0.conj().T@D0); Pf=U0[:,:kfree]@U0[:,:kfree].conj().T
for name,P in [('P=1',np.eye(n)),('P=12 low D(U\')',Pl),('P=%d free low'%kfree,Pf)]:
    lhs=np.trace(dD@P@dD.conj().T).real
    rh,_=rho(ep,vp,P); rhsL=(d/(4*np.pi*mu))*np.sum([eps[2*i+mu_]**2*rh[k] for k,(i,mu_) in enumerate(bl)])
    lc=np.sign(e)*np.maximum(np.abs(e),mu1); lcp=np.sign(ep)*np.maximum(np.abs(ep),mu1)
    rc,Nm=rho(lcp,vp,P); a=(d/(4*np.pi*mu1))*np.sum([eps[2*i+mu_]**2*rc[k] for k,(i,mu_) in enumerate(bl)])
    G2=(v*np.where(np.abs(e)<mu1,(mu1-np.abs(e))**2,0))@v.conj().T; G2p=(vp*np.where(np.abs(ep)<mu1,(mu1-np.abs(ep))**2,0))@vp.conj().T
    cref=(np.trace(G2@Nm).real+np.trace(G2p@Nm).real)/(2*np.pi*mu1); ccr=0.5*(N+Np)
    rX=(np.sqrt(a)+np.sqrt(cref))**2; rXc=(np.sqrt(a)+np.sqrt(ccr))**2
    print('%-18s LHS=%.4e | L\'(actual mu): RHS=%.3e ratio=%.3e | L\'_X: a=%.3e c_ref=%.3e c_crude=%.1f RHS_ref=%.3e ratio=%.3f RHS_crude=%.3e ratio=%.4f'%(
        name,lhs,rhsL,lhs/rhsL,a,cref,ccr,rX,lhs/rX,rXc,lhs/rXc))
print('[t=%.1fs]'%(time.time()-t0))
