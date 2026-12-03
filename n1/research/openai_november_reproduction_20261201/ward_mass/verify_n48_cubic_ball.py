import sys,json,math,time
import numpy as np
from scipy.special import ive
from numpy.polynomial.legendre import leggauss
data=json.load(sys.stdin)
mid=lambda v,bits=512:(int(v[0])+int(v[1]))/(2*(2**bits))
AP,D,WW,RR,XX,GA,AZ=data
beta0=4*np.log(48)
table=D
N=48; beta=4*np.log(N)
eye=np.eye
s1=np.array([[0,1],[1,0]]);s2=np.array([[0,-1j],[1j,0]]);s3=np.diag([1,-1])
g0=np.diag([1,1,-1,-1]); gs=[np.block([[np.zeros((2,2)),-1j*u],[1j*u,np.zeros((2,2))]]) for u in [s1,s2,s3]]
gam=[eye(4),g0]+gs

def block(dx):
 t,*z=dx;n=sum(abs(w) for w in z)
 if n>2 or any(abs(w)>1 for w in z):raise Exception('displacement '+str(dx))
 coeff0,coeff1,coeff2=[mid(k,96) for k in AP[str(abs(t))+":"+["0","e1","e1+e2"][n]]]
 coeff=[coeff0,np.sign(t)*coeff1,*[w*coeff2 for w in z]]
 return np.kron(np.einsum('i,ijk->jk',coeff,gam),eye(3))
def G(A,B):
 return np.block([[block(tuple(x-y for x,y in zip(i,j))) for j in B] for i in A])
A=[(t,x,0,0) for t in [0,1,2] for x in [0,1]]
B=[(17,x,0,0) for x in [0,1]]
S0=[(1,0,0,0)];R0=[(17,0,1,0)]
minus=np.kron(np.vstack([eye(2),-1j*s1])/np.sqrt(2),eye(3)); plus=np.kron(np.vstack([eye(2),1j*s1])/np.sqrt(2),eye(3))
def proj(n,opp=False):
 return np.block([[ ( (plus if (i%2==0)^opp else minus) if i==j else np.zeros((12,6)) ) for j in range(n)] for i in range(n)])
UA,VA=proj(6,True),proj(6);UB,VB=proj(2,True),proj(2)
AA=VA.conj().T@G(A,A)@UA;BB=VB.conj().T@G(B,B)@UB
AB=VA.conj().T@G(A,B)@UB; BA=VB.conj().T@G(B,A)@UA
As=VA.conj().T@G(A,S0);Bs=VB.conj().T@G(B,S0)
rA=G(R0,A)@UA;rB=G(R0,B)@UB;rs=G(R0,S0)
print("d",BB[0,6],"cross",np.linalg.norm(AB,2),flush=True)
def J(u):
 x,y,z=np.moveaxis(u,-1,0); o=np.zeros_like(x)
 return np.stack([o,-z,y,z,o,-x,-y,x,o],axis=-1).reshape(u.shape[:-1]+(3,3))
def R(q):
 u=q[...,1:]; j=J(u);return eye(3)+2*j@j+2*q[...,0,None,None]*j
def C(q):
 rot=R(q);D=eye(3)-rot
 n=q.shape[1];sz=n*12;v=np.zeros((len(q),sz,sz))
 for k in range(n):
  for p in range(2):
   o=k*12+p*3; v[:,o:o+3,o+6:o+9]=D[:,k];v[:,o+6:o+9,o:o+3]=np.swapaxes(D[:,k],-1,-2)
 return v

ERRADD=2.**-46
ERRMUL=2.**-40
def fnorm(x):
    x=np.asarray(x)
    return (1+2.**-34)*np.sqrt(np.sum(x.real*x.real+x.imag*x.imag,axis=(-2,-1)))+1e-280
class Ball:
    def __init__(self,z,e=0):
        self.z=np.asarray(z)
        self.e=np.asarray(e)*(1+2.**-36)+1e-280
        self.n=fnorm(self.z)
    def __add__(self,that):
        if not isinstance(that,Ball): that=Ball(that)
        return Ball(self.z+that.z,self.e+that.e+ERRADD*(self.n+that.n))
    def __neg__(self): return Ball(-self.z,self.e)
    def __sub__(self,that): return self+-that
    def __matmul__(self,that):
        return Ball(self.z@that.z,self.n*that.e+self.e*that.n+self.e*that.e+ERRMUL*self.n*that.n)
    def norm(self): return self.n+self.e
    def scalar(self,z,e=0):
        return Ball(self.z*np.asarray(z)[...,None,None],np.abs(z)*self.e+np.asarray(e)*self.norm()+ERRADD*np.abs(z)*self.n)
def transpose(x): return Ball(x.z.swapaxes(-1,-2),x.e)
def kmap(z,order):
    # z outer z; order = mapping of axes to a,d,b,c. Tensor Frobenius norm is the product.
    a=z.z
    p=np.einsum('ab,cd->'+order,a,a).reshape(144,144) 
    return Ball(p,2*z.n*z.e+z.e*z.e+ERRADD*z.n*z.n)
def vr(x): return Ball(x.z.reshape((-1,1,144)),x.e)
def trace_inner(x,y):
    out=np.einsum("...ij,...ji->...",x.z,y.z,optimize=True)
    e=x.n*y.e+x.e*y.n+x.e*y.e+ERRMUL*x.n*y.n
    return out,e
def lu_verify(M):
    a=M.z.copy();n=a.shape[-1];org=a.copy();rows=np.arange(len(a));ll=np.broadcast_to(np.eye(n),a.shape).astype(complex).copy()
    perm=np.ones(len(a))
    for k in range(n-1):
        ix=k+np.argmax(np.abs(a[:,k:,k]),axis=1);perm=np.where(ix==k,perm,-perm)
        anew=a[rows,ix,:].copy(); a[rows,ix,:]=a[:,k,:];a[:,k,:]=anew
        onew=org[rows,ix,:].copy(); org[rows,ix,:]=org[:,k,:];org[:,k,:]=onew
        lnew=ll[rows,ix,:k].copy();ll[rows,ix,:k]=ll[:,k,:k];ll[:,k,:k]=lnew
        ll[:,k+1:,k]=a[:,k+1:,k]/a[:,k,k,None]
        a[:,k+1:,k+1:]-=ll[:,k+1:,k,None]*a[:,k,None,k+1:]
        a[:,k+1:,k]=0
    tmp=Ball(ll)@Ball(a)
    resid=(Ball(org,M.e)-tmp).norm()
    r=9*resid*(1+2.**-32)
    if np.max(r)>1e-4: raise Exception('determinant residual')
    dmid=perm*np.prod(np.diagonal(a,axis1=-2,axis2=-1),axis=1)
    # Exact determinant of the proven LU approximation versus physical positive D.
    rad=3*n*r*np.abs(dmid)+ERRMUL*np.prod(np.abs(np.diagonal(a,axis1=-2,axis2=-1)),axis=1)
    if np.any(dmid.real-rad<=0): raise Exception('nonpositive Pfaffian square enclosure')
    pf=np.sqrt(dmid.real)
    eps=rad/np.sqrt(dmid.real-rad)*(1+2.**-32)+ERRADD*pf
    return pf,eps
def dress_ball(q,GG,qerr=2e-12):
    cb=Ball(C(q),qerr)
    M=Ball(eye(GG.z.shape[-1]))+cb@GG
    xx=np.linalg.solve(M.z,cb.z)
    resid=(M@Ball(xx)-cb).norm()
    X=Ball(xx,9*resid*(1+2**-32))
    pf,pe=lu_verify(M)
    return X,pf,pe

AA,BB,As,rB=[Ball(v,2e-13) for v in [AA,BB,As,rB]]
AB,BA,Bs,rA,rs=[Ball(1e6*v,2e-13) for v in [AB,BA,Bs,rA,rs]]
directions=np.concatenate([eye(3),-eye(3),np.array(np.meshgrid(*[[-1,1]]*3)).reshape(3,-1).T/np.sqrt(3)])
wv=np.array([1/15]*6+[3/40]*8)
rad=np.array([.2,.4]);t=np.sqrt(1-rad**2)
qR=np.concatenate([np.column_stack([np.repeat(ti,14),rr*directions]) for ti,rr in zip(t,rad)])
Z,pB,pBe=dress_ball(qR[:,None,:],BB,qerr=2e-14)
rw=np.array([mid(v) for v in RR]); W=(rw[:,None]*wv[None,:]).reshape(-1)
first=[];second=[]
for k in range(3):
    acc1=Ball(np.zeros((12,12)))
    acc2=Ball(np.zeros((144,144)))
    for n in range(len(qR)):
        z=Ball(Z.z[n],Z.e[n]); kw=W[n]*pB[n]*qR[n,k+1]
        dwe=abs(W[n])*pBe[n]+2e-14
        acc1=acc1+z.scalar(kw,dwe)
        acc2=acc2+(-kmap(z,'adbc')+kmap(z,'abdc').scalar(.5)).scalar(kw,dwe)
    first.append(acc1);second.append(acc2)
tr=np.array([[np.kron(gs[1],eye(3)[:,c,None]@eye(3)[None,k,:]) for c in range(3)] for k in range(3)])
def multiply(x,y):
 return np.concatenate([x[...,0:1]*y[...,0:1]-np.sum(x[...,1:]*y[...,1:],axis=-1,keepdims=True),x[...,0:1]*y[...,1:]+y[...,0:1]*x[...,1:]+np.cross(x[...,1:],y[...,1:])],axis=-1)

def score(q):
 X,pf,pe=dress_ball(q,AA);s0=X@As;S1=X@AB
 u=Bs-BA@s0;Y=BA@S1;d1=rA@S1;z0=rs-rA@s0
 qc=q[:,1].copy();qc[:,1:]*=-1
 a=(multiply(q[:,2],qc)-multiply(q[:,0],qc))[:,1:]
 acc=np.zeros(len(q),complex);ae=np.zeros(len(q));m=1
 for k in range(3):
  Z1=first[k]; tau,te=trace_inner(Z1,Y)
  L1=d1@Z1@u-z0.scalar(.5*tau,.5*te)
  hh=vr(Y)@transpose(second[k]);L2=rB@Ball(hh.z.reshape(-1,12,12),hh.e)@u
  tor=Ball(np.einsum('nc,cij->nij',a,tr[k]),3e-12)
  t,te=trace_inner(tor,L1+L2);acc+=t;ae+=te
 ae=(ae+ERRADD*3*(1+np.abs(acc)))*(1+2**-35)
 return pf*acc/4, (pf*ae+np.abs(acc)*pe+ae*pe+ERRADD*np.abs(pf*acc))/4
rad0=np.array([.18,.12,.25]); ax=np.array([[1,0,0],[0,0,1],[0,1,0]])
q0=np.column_stack([np.sqrt(1-rad0**2),rad0[:,None]*ax]);print("fixture scaled",score(q0[None]),flush=True)
xa=np.array([mid(v) for v in XX]);wa=np.array([mid(v) for v in GA])
angles=np.array([[mid(v) for v in row] for row in AZ])
def grids(s,hs,ws,naz):
 b0=np.sqrt(26+10*s);v=np.array([5+s,0,0,np.sqrt(1-s*s)])/b0;d0=np.array([-v[3],0,0,v[0]])
 n=np.stack([np.zeros(naz),angles[:naz,0],angles[:naz,1],np.zeros(naz)],axis=-1)
 w=xa[:,None,None]*d0+np.sqrt(1-xa**2)[:,None,None]*n[None,:,:]
 h=np.array(hs); q=h[:,None,None,None]*v+np.sqrt(1-h*h)[:,None,None,None]*w
 weights=np.broadcast_to(np.array(ws)[:,None,None]*wa[None,:,None]/naz,q.shape[:-1])
 return q.reshape(-1,4),weights.reshape(-1)

glob=np.array([mid(v) for v in WW])
acc=0j; ep=0.
for j,(s,sw,bs,hs,ws) in enumerate(table[:70]):
 qL,wL=grids(s,hs,ws,1);qR,wR=grids(s,hs,ws,10)
 qC=np.array([s,0,0,np.sqrt(1-s*s)])
 q=np.stack([np.repeat(qL,len(qR),axis=0),np.broadcast_to(qC,(len(qL)*len(qR),4)),np.tile(qR,(len(qL),1))],axis=1)
 out=[score(q[k:k+250]) for k in range(0,len(q),250)]
 val=np.concatenate([o[0] for o in out]); rad=np.concatenate([o[1] for o in out])
 w=np.repeat(wL,len(qR))*np.tile(wR,len(qL))
 raw=np.dot(val,w)
 er=np.dot(rad,w)+2.**-34*np.dot(abs(val)+rad,w)+1e-10*np.max(abs(val)+rad)
 acc+=glob[j]*raw;ep+=glob[j]*er
 if (j+1)%5==0 or j==0: print("central scaled",j+1,raw,er,acc,ep,flush=True)
# Additional finite weighted-sum rounding/pruning budgets in scaled units.
ep += 1e-10 + 4.72e-20*1250 + 3.1e-10
print("CERT_CUBIC",acc,ep, "in 1e-18 unscaled units",flush=True)
