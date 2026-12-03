import sys,json,math
import numpy as np
from numpy.linalg import solve
data=json.load(sys.stdin)
mid=lambda v,bits=96:(int(v[0])+int(v[1]))/(2*(2**bits))
AP,D,WA,WB,xa,wa,angles,tailB=data
xa,wa,angles=np.array(xa),np.array(wa),np.array(angles)
eye=np.eye
s1=np.array([[0,1],[1,0]]);s2=np.array([[0,-1j],[1j,0]]);s3=np.diag([1,-1])
g0=np.diag([1,1,-1,-1]); gs=[np.block([[np.zeros((2,2)),-1j*u],[1j*u,np.zeros((2,2))]]) for u in [s1,s2,s3]]
gam=[eye(4),g0]+gs
keys={"000":"0","100":"e1","200":"2e1","110":"e1+e2","210":"2e1+e2","111":"e1+e2+e3"}
def block(dx):
    t,*z=dx
    pat=''.join(str(k) for k in sorted(map(abs,z),reverse=True))
    aa,bb,cc,dd=[mid(a) for a in AP[str(abs(t))+":"+keys[pat]]]
    sv=[np.sign(k)*(dd if pat=="210" and abs(k)==1 else cc) for k in z]
    return np.kron(np.einsum('i,ijk->jk',[aa,np.sign(t)*bb,*sv],gam),eye(3))
def G(A,B):
 return np.block([[block(tuple(x-y for x,y in zip(i,j))) for j in B] for i in A])
A=[(t,x,0,0) for t in [0,1,2] for x in [0,1]]
B=[(t,x,0,0) for t in [17,18] for x in [0,1]]
S0=[(1,0,0,0)];R0=[(17,0,1,0)]
minus=np.kron(np.vstack([eye(2),-1j*s1])/np.sqrt(2),eye(3)); plus=np.kron(np.vstack([eye(2),1j*s1])/np.sqrt(2),eye(3))
def proj(n,opp=False):
 return np.block([[ ( (plus if (i%2==0)^opp else minus) if i==j else np.zeros((12,6)) ) for j in range(n)] for i in range(n)])
UA,VA=proj(6,True),proj(6);UB,VB=proj(4,True),proj(4)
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
def grids(s,hs,ws,naz):
 b0=np.sqrt(26+10*s);v=np.array([5+s,0,0,np.sqrt(1-s*s)])/b0;d0=np.array([-v[3],0,0,v[0]])
 n=np.stack([np.zeros(naz),angles[:naz,0],angles[:naz,1],np.zeros(naz)],axis=-1)
 w=xa[:,None,None]*d0+np.sqrt(1-xa**2)[:,None,None]*n[None,:,:]
 h=np.array(hs); q=h[:,None,None,None]*v+np.sqrt(1-h*h)[:,None,None,None]*w
 weights=np.broadcast_to(np.array(ws)[:,None,None]*wa[None,:,None]/naz,q.shape[:-1])
 return q.reshape(-1,4),weights.reshape(-1)


AA,BB=[Ball(v,2e-13) for v in [AA,BB]]
def vac(q,GG):
    c=Ball(C(q),2e-12)
    return lu_verify(Ball(eye(GG.z.shape[-1]))+c@GG)
def integ(q,w,g):
    rr=[vac(q[k:k+250],g) for k in range(0,len(q),250)]
    val=np.concatenate([x[0] for x in rr]);ep=np.concatenate([x[1] for x in rr])
    return np.dot(val,w),np.dot(ep,w)+1e-10*np.max(abs(val)+ep)
vA=eA=vB=eB=0.
for j,(s,sw,bs,hs,ws) in enumerate(D):
    qL,wL=grids(s,hs,ws,1);qR,wR=grids(s,hs,ws,10)
    qC=np.array([s,0,0,np.sqrt(1-s*s)])
    q=np.stack([np.repeat(qL,len(qR),axis=0),np.broadcast_to(qC,(len(qL)*len(qR),4)),np.tile(qR,(len(qL),1))],axis=1)
    fA,pA=integ(q,np.repeat(wL,len(qR))*np.tile(wR,len(qL)),AA)
    qq=np.stack([np.broadcast_to(qC,qL.shape),qL],axis=1)
    fB,pB=integ(qq,wL,BB)
    vA+=WA[j]*fA;eA+=WA[j]*pA
    vB+=WB[j]*fB;eB+=WB[j]*pB
    if (j+1)%10==0:print(j+1,vA,eA,vB,eB,flush=True)
eA+=1e-10+2e-12+4.72e-20*5.3
eB+=1e-10+2e-12+tailB*1.41
raw=vA*vB; rad=abs(vA)*eB+abs(vB)*eA+eA*eB+1.2e-11*1.42*5.3
print('VAC_A_B_AND_FULL',vA,eA,vB,eB,raw,rad,flush=True)
