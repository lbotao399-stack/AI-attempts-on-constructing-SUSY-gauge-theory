import sys,json,math
import numpy as np
from numpy.linalg import solve
N=48
AP,D,WA,WB,xa,wa,angles,tailB=json.load(sys.stdin)
REF='--reflected' in sys.argv
TD=16 if REF else 18
mid=lambda v,bits=96:(int(v[0])+int(v[1]))/(2*(2**bits))


eye=np.eye
s1=np.array([[0,1],[1,0]]);s2=np.array([[0,-1j],[1j,0]]);s3=np.diag([1,-1])
g0=np.diag([1,1,-1,-1]); gs=[np.block([[np.zeros((2,2)),-1j*u],[1j*u,np.zeros((2,2))]]) for u in [s1,s2,s3]]
gam=[eye(4),g0]+gs
def block(dx):
    t,*z=dx
    order=sorted(range(3),key=lambda k:-abs(z[k]))
    pat=','.join(str(abs(z[k])) for k in order)
    aa,bb,*strengths=[mid(a) for a in AP[str(abs(t))+":"+pat]]
    sv=np.zeros(3)
    for rank,k in enumerate(order):sv[k]=np.sign(z[k])*strengths[rank]
    return np.kron(np.einsum('i,ijk->jk',[aa,np.sign(t)*bb,*sv],gam),eye(3))
def G(A,B):
 return np.block([[block(tuple(x-y for x,y in zip(i,j))) for j in B] for i in A])
A=[(t,x,0,0) for t in [0,1,2] for x in [0,1]]
B=[(t,x,0,0) for t in [17,TD] for x in [0,1]]
S0=[(1,0,0,0)];R0=[(17,0,1,0)]
minus=np.kron(np.vstack([eye(2),-1j*s1])/np.sqrt(2),eye(3)); plus=np.kron(np.vstack([eye(2),1j*s1])/np.sqrt(2),eye(3))
def proj(n,opp=False):
 return np.block([[ ( (plus if (i%2==0)^opp else minus) if i==j else np.zeros((12,6)) ) for j in range(n)] for i in range(n)])
UA,VA=proj(6,True),proj(6);UB,VB=proj(4,True),proj(4)
AA=VA.conj().T@G(A,A)@UA;BB=VB.conj().T@G(B,B)@UB
AB=VA.conj().T@G(A,B)@UB; BA=VB.conj().T@G(B,A)@UA
As=VA.conj().T@G(A,S0);Bs=VB.conj().T@G(B,S0)
rA=G(R0,A)@UA;rB=G(R0,B)@UB;rs=G(R0,S0)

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


from scipy.stats import qmc
from scipy.integrate import cumulative_trapezoid
def dress(q,G):
  c=C(q);M=eye(G.shape[-1])+c@G;return np.linalg.solve(M,c),np.sqrt(np.linalg.det(M)).real
def qr_mul(x,y):
 return np.concatenate([x[...,0:1]*y[...,0:1]-np.sum(x[...,1:]*y[...,1:],axis=-1,keepdims=True),x[...,0:1]*y[...,1:]+y[...,0:1]*x[...,1:]+np.cross(x[...,1:],y[...,1:])],axis=-1)
def qr_inv(q):
 t=q.copy();t[:,1:]*=-1;return t
bottom=eye(3)[2]
e0=np.array([1,0,0,0])
def sp(h,full):
 return [(h,0,0,0),(h,1,0,0)]+([(h,x,a,b) for x in [0,1] for a,b in [(1,0),(-1,0),(0,1),(0,-1)]] if full else [])
def mat_clover(L,R,mag=None):
  e=g0@gs[0];a=L[:,None,None,1:]/4;b=R[:,None,None,1:]/4
  mats=[(e[None,:,:,None]*v).reshape(-1,4,12) for v in [a,b]]
  if mag is not None:
    md=mag[:,None,None,:]/4
    d=[((gs[0]@gs[k])[None,:,:,None]*md).reshape(-1,4,12) for k in [1,2]]
    mats+=([d[0],-d[0],d[1],-d[1]])*2
  return np.concatenate(mats,axis=2)
def make(q,h,full):
  Q={k:q[:,i] for i,k in enumerate([0,1,2,17,TD])}
  ident=np.broadcast_to(e0,Q[1].shape)
  z=Q.get(h,ident);x=Q.get(h-1,ident);y=Q.get(h+1,ident)
  L=qr_mul(z,qr_inv(x))+qr_mul(y,qr_inv(z))
  R=qr_mul(qr_inv(x),z)+qr_mul(qr_inv(z),y)
  return mat_clover(L,R,z[:,1:] if full else None)
P=sp(1,True)
bar_metric=np.kron(eye(len(P)),np.kron(g0,eye(3)))
VA0=VA.conj().T@G(A,P);VB0=VB.conj().T@G(B,P)
specs=[(17,True),(16,False),(18,False),(TD,True)]
buffers=[(G(sp(h,f),A)@UA,G(sp(h,f),B)@UB,G(sp(h,f),P)) for h,f in specs]
def rows(q):
  X,pA=dress(q[:,:3],AA);Z,pB=dress(q[:,3:],BB)
  kit=make(q,1,True)
  bar=bar_metric@kit.conj().swapaxes(-2,-1)@g0
  Xs=X@(VA0@bar); XB=X@AB;u=VB0@bar-BA@Xs;Y=BA@XB;Zu=Z@u;ZY=Z@Y
  tr=np.trace(ZY,axis1=-2,axis2=-1); p=pA*pB
  out=[]
  for (h,f), (ga,gb,dc) in zip(specs,buffers):
    K=make(q,h,f);R=K@ga;L=K@gb;M0=(K@dc)@bar-R@Xs
    F3=((R@XB-L@ZY)@Zu-.5*tr[:,None,None]*(M0-L@Zu))*p[:,None,None]
    z=np.diagonal(F3,axis1=-2,axis2=-1)
    out.extend([z[:,:2].sum(axis=1).real/N**3,-z[:,2:].sum(axis=1).real/N**3])
  return np.stack(out,axis=1)

from itertools import permutations,product
Ka=VA.conj().T
Kb=VB.conj().T
# Dimensions of X_A/X_B in noncolor channels.
ia=AA.shape[0]//3; ib=BB.shape[0]//3
def nc(x):return x[::3,::3]
def augA(n):
   return np.block([[np.eye(n*12),np.zeros((n*12,UA.shape[1]))]])
# Static crossing kernels in enlarged pin spaces. A pin has U_A tail (column);
# B pin has V_B^* tail (row).
def cross(h,full):
   Q=sp(h,full)
   return (nc(np.vstack([G(Q,A)@UA,BA])),
           nc(AB),
           nc(np.hstack([VB0,BA])),
           nc(np.block([[G(Q,P),G(Q,A)@UA],[VB0,BA]])))
def epsX(x):
   n=x.shape[1]//3;m=x.shape[2]//3
   xx=x.reshape(len(x),n,3,m,3)
   cyc=[(1,2),(2,0),(0,1)]
   return np.stack([xx[:,:,i,:,j]-xx[:,:,j,:,i] for i,j in cyc],axis=-1)
def Amom(q,w):
   X,p=dress(q,AA)
   KIT=make(np.concatenate([q,np.broadcast_to(e0,(len(q),2,4))],axis=1),1,True)
   bar=bar_metric@KIT.conj().swapaxes(-2,-1)@g0
   reff=np.concatenate([bar,-X@(VA0@bar)],axis=1).reshape(len(q),-1,3,4)
   V=epsX(X).transpose(0,3,1,2).reshape(-1,ia*ia)
   U=reff.transpose(0,2,1,3).reshape(-1,reff.shape[1]*4)
   return (V.T@(U*np.repeat(w*p/6,3)[:,None])).reshape(ia,ia,reff.shape[1],4)
def Bmom(q,w):
   X,p=dress(q,BB)
   n=len(q)
   pad=np.concatenate([np.broadcast_to(e0,(len(q),3,4)),q],axis=1)
   moments=[]
   V=epsX(X).transpose(0,3,1,2).reshape(-1,ib*ib)
   for (h,f),(_,gb,_) in zip(specs,buffers):
      K=make(pad,h,f)
      leff=np.concatenate([K,-(K@gb)@X],axis=2).reshape(n,4,-1,3)
      U=leff.transpose(0,3,2,1).reshape(-1,leff.shape[2]*4)
      moments.append((V.T@(U*np.repeat(w*p/6,3)[:,None])).reshape(ib,ib,leff.shape[2],4))
   return moments
def fuse(M,N,h,f):
   QA,AB1,LP,QP=cross(h,f)
   inv=np.einsum("klqr,ijps,qi,jk,lp->rs",N,M,QA,AB1,LP,optimize=True)
   sea=np.einsum("klqr,ijps,li,jk,qp->rs",N,M,nc(BA),AB1,QP,optimize=True)
   out=6*inv+3*sea;d=out.diagonal()
   return np.array([d[:2].sum().real/NL**3,-d[2:].sum().real/NL**3])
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


def blockappend(a,b,axis):
    return Ball(np.concatenate([a.z,b.z],axis=axis),a.e+b.e)
def make_tensor(X,p,pe,U,w):
    n=len(p);ax=X.z.shape[1]//3;dx=epsX(X.z)
    VV=dx.transpose(0,3,1,2).reshape(-1,ax*ax)
    uu=U.z if U.z.shape[-1]==4 else U.z.swapaxes(-1,-2)
    uu=uu.reshape(n,-1,3,4)
    UR=uu.transpose(0,2,1,3).reshape(-1,uu.shape[1]*4)
    mw=np.repeat(np.sqrt(w*p/6),3)[:,None]
    V=VV*mw; R=UR*mw
    c=(V.T@R).reshape(ax,ax,uu.shape[1],4)
    xn=fnorm(dx.reshape(n,-1,1));un=U.n;ue=U.e
    xe=np.sqrt(2)*X.e+ERRADD*np.sqrt(2)*X.n
    per=(p*(xn*ue+un*xe+xe*ue)+pe*(xn+xe)*(un+ue))/6
    e=(np.dot(w,per)+2.**-37*fnorm(V)*fnorm(R)+2e-12*np.dot(w,p*xn*un)/6)*(1+2**-36)
    # flatten for a generic tensor Ball norm
    return c,float(e)
def amap(q,w):
   X,p,pe=dress_ball(q,BB_A)
   KIT=Ball(make(np.concatenate([q,np.broadcast_to(e0,(len(q),2,4))],axis=1),1,True),5e-12)
   bar=Ball(bar_metric@KIT.z.conj().swapaxes(-2,-1)@g0,KIT.e)
   reff=blockappend(bar,-(X@(Ball(VA0,2e-13)@bar)),axis=1)
   return make_tensor(X,p,pe,reff,w)
def bmap(q,w):
   X,p,pe=dress_ball(q,BB_B)
   pad=np.concatenate([np.broadcast_to(e0,(len(q),3,4)),q],axis=1)
   out=[]
   for (h,f),(_,gb,_) in zip(specs,buffers):
      K=Ball(make(pad,h,f),5e-12)
      leff=blockappend(K,-((K@Ball(gb,2e-13))@X),axis=2)
      out.append(make_tensor(X,p,pe,leff,w))
   return out
def plus(a,b):
   if a is None:return b
   return a[0]+b[0],(a[1]+b[1]+ERRADD*(fnorm(a[0].reshape(-1,1))+fnorm(b[0].reshape(-1,1))))*(1+2**-36)
def fuse_interval(M,N,h,f):
   QA,AB1,LP,QP=(1e6*z for z in cross(h,f))
   BA1=1e6*nc(BA)
   TA,eA=M;TB,eB=N
   normA=fnorm(TA.reshape(-1,1));normB=fnorm(TB.reshape(-1,1))
   ea0=eA+5e-11; eb0=eB+7e-12
   def err(xs):
      ns=[normA,normB,*[fnorm(z) for z in xs]]
      es=[ea0,eb0,2e-13,2e-13,2e-13]
      s=0.
      for j in range(5):
          s+=es[j]*np.prod([ns[k]+es[k] if k<j else ns[k] for k in range(5) if k!=j])
      return (s+2.**-28*np.prod(ns))*(1+2.**-35)
   inv=np.einsum("klqr,ijps,qi,jk,lp->rs",TB,TA,QA,AB1,LP,optimize=True)
   sea=np.einsum("klqr,ijps,li,jk,qp->rs",TB,TA,BA1,AB1,QP,optimize=True)
   out=6*inv+3*sea; ep=(6*err([QA,AB1,LP])+3*err([BA1,AB1,QP])+ERRADD*fnorm(out))*1e-18/NL**3*np.sqrt(2.)
   d=out.diagonal()*1e-18/NL**3
   return np.array([d[:2].sum().real,-d[2:].sum().real]),ep
NL=48
from itertools import permutations, product
rots=np.array([np.diag(s)@eye(3)[list(p)] for p in permutations(range(3)) for s in product([-1,1],repeat=3) if np.linalg.det(np.diag(s)@eye(3)[list(p)])>0])
rad=np.array([.18,.12,.25,.19,.16]); axes=np.array([[1,0,0],[0,0,1],[0,1,0],[0,0,1],[0,1,0]])
qq=np.column_stack([np.sqrt(1-rad**2),rad[:,None]*axes]);pack=np.tile(qq,(24,1,1))
pack[:,3:,1:]=np.einsum('kij,aj->kai',rots,qq[3:,1:])
direct=rows(pack).mean(0)
sep=np.concatenate([fuse(Amom(qq[None,:3],np.ones(1)),x,*hh) for x,hh in zip(Bmom(qq[None,3:],np.ones(1)),specs)])
print('fixture direct, separate',direct,sep,flush=True)
assert np.max(np.abs(direct-sep))<1e-40
xa,wa,angles=np.asarray(xa),np.asarray(wa),np.asarray(angles)
def grids(s,hs,ws,naz):
 b0=np.sqrt(26+10*s);v=np.array([5+s,0,0,np.sqrt(1-s*s)])/b0;d0=np.array([-v[3],0,0,v[0]])
 n=np.stack([np.zeros(naz),angles[:naz,0],angles[:naz,1],np.zeros(naz)],axis=-1)
 w=xa[:,None,None]*d0+np.sqrt(1-xa**2)[:,None,None]*n[None,:,:]
 h=np.array(hs); q=h[:,None,None,None]*v+np.sqrt(1-h*h)[:,None,None,None]*w
 weights=np.broadcast_to(np.array(ws)[:,None,None]*wa[None,:,None]/naz,q.shape[:-1])
 return q.reshape(-1,4),weights.reshape(-1)
BB_A=Ball(AA,2e-13);BB_B=Ball(BB,2e-13)
Btot=None
for j,(s,sw,bs,hs,ws) in enumerate(D):
 qL,wL=grids(s,hs,ws,1);qC=np.array([s,0,0,np.sqrt(1-s*s)])
 QB=np.stack([np.broadcast_to(qC,qL.shape),qL],axis=1)
 Ms=bmap(QB,wL*WB[j])
 Btot=Ms if Btot is None else [plus(a,b) for a,b in zip(Btot,Ms)]
print('sink complete e,n',[(a[1],fnorm(a[0].reshape(-1,1))) for a in Btot],flush=True)
Atot=None
for j,(s,sw,bs,hs,ws) in enumerate(D):
 qL,wL=grids(s,hs,ws,1);qR,wR=grids(s,hs,ws,10)
 qC=np.array([s,0,0,np.sqrt(1-s*s)])
 q=np.stack([np.repeat(qL,len(qR),axis=0),np.broadcast_to(qC,(len(qL)*len(qR),4)),np.tile(qR,(len(qL),1))],axis=1)
 w=np.repeat(wL,len(qR))*np.tile(wR,len(qL))*WA[j]
 for i in range(0,len(q),250):Atot=plus(Atot,amap(q[i:i+250],w[i:i+250]))
 if (j+1)%5==0:
    rr=[fuse_interval(Atot,x,*hh) for x,hh in zip(Btot,specs)]
    r=np.concatenate([z[0] for z in rr]); print('FRO-CUBIC-rad',Atot[1],fnorm(Atot[0].reshape(-1,1)),[z[1] for z in rr],flush=True)
    a,b,l,m,n,o,p,s0=r;c1=a-b;c2=a+b;t1=(n+o-l-m)/2;t2=(n-o-l+m)/2
    S1=((n+o-p-s0) if REF else (p+s0-l-m))/2-2*t1
    S2=((n-o-p+s0) if REF else (p-s0-l+m))/2-2*t2
    print('reflected',REF,'node',j+1,'r',r,'c,t,s',[c1,c2,t1,t2,S1,S2],'P,delta',[S2*t1-S1*t2,c1*t2-c2*t1],flush=True)
