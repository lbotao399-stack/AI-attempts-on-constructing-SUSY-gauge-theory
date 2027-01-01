import numpy as np, itertools as it, math
Pmod=4093;ii0=0
def inv0(x):return pow(int(x),-1,Pmod)
def modconst(x):
 a=np.asarray(x)
 if a.dtype.kind in 'iu':return a.astype(np.int64)%Pmod
 def f(z):
  z=complex(z);nr,dr=z.real.as_integer_ratio();ni,di=z.imag.as_integer_ratio()
  return (nr*inv0(dr%Pmod)+ii0*ni*inv0(di%Pmod))%Pmod
 return np.vectorize(f,otypes=[np.int64])(a)
class M:
 __array_priority__=2000
 def __init__(self,x,raw=False):self.x=x%Pmod if raw else modconst(x)
 @staticmethod
 def cast(x):return x if isinstance(x,M) else M(x)
 @property
 def shape(self):return self.x.shape
 def __len__(self):return len(self.x)
 @property
 def T(self):return M(self.x.T,True)
 def swapaxes(self,*a):return M(self.x.swapaxes(*a),True)
 def __getitem__(self,k):return M(self.x[k],True)
 def sum(self,*a,**kw):return M(self.x.sum(*a,**kw),True)
 def __neg__(self):return M(-self.x,True)
 def __add__(self,b):
  if isinstance(b,J):return NotImplemented
  return M(self.x+M.cast(b).x,True)
 __radd__=__add__
 def __sub__(self,b):
  if isinstance(b,J):return NotImplemented
  return M(self.x-M.cast(b).x,True)
 def __rsub__(self,b):return M.cast(b)-self
 def __mul__(self,b):
  if isinstance(b,J):return NotImplemented
  return M(self.x*M.cast(b).x,True)
 __rmul__=__mul__
 def inv(self):
  if np.any(self.x==0):raise ZeroDivisionError
  return M(powarr(self.x,Pmod-2),True)
 def __truediv__(self,b):
  if isinstance(b,J):return NotImplemented
  return self*M.cast(b).inv()
 def __rtruediv__(self,b):return M.cast(b)*self.inv()
 def __matmul__(self,b):
  if isinstance(b,J):return NotImplemented
  return M(self.x@M.cast(b).x,True)
 def __rmatmul__(self,b):return M.cast(b)@self
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  r=M(1);z=self
  while n:
   if n&1:r=r*z
   z=z*z;n//=2
  return r
 def __array_ufunc__(self,uf,method,*args,**kw):
  if any(isinstance(x,(J,Mom)) for x in args):return NotImplemented
  if method!='__call__' or kw:raise RuntimeError((uf,method,kw))
  a=[M.cast(x) for x in args]
  if uf==np.add:return a[0]+a[1]
  if uf==np.subtract:return a[0]-a[1]
  if uf==np.multiply:return a[0]*a[1]
  if uf==np.divide or uf==np.true_divide:return a[0]/a[1]
  if uf==np.matmul:return a[0]@a[1]
  if uf==np.negative:return -a[0]
  raise RuntimeError((uf,args))
def meinsum(s,*xs):
 if '...' in s:s=s.replace('...','b')
 lhs,rhs=s.split('->');parts=lhs.split(',');xs=[M.cast(x).x for x in xs];sizes={}
 for p,x in zip(parts,xs):
  for a,d in zip(p,x.shape):
   if a in sizes:assert sizes[a]==d
   sizes[a]=d
 order=list(rhs)+[a for a in sizes if a not in rhs];out=1
 for p,x in zip(parts,xs):
  perm=sorted(range(len(p)),key=lambda i:order.index(p[i]));x=x.transpose(perm);sh=[1]*len(order)
  for i in perm:sh[order.index(p[i])]=sizes[p[i]]
  out=(out*x.reshape(sh))%Pmod
 if len(order)>len(rhs):out=out.sum(axis=tuple(range(len(rhs),len(order))))%Pmod
 return M(out,True)
def powarr(x,n):
 y=np.ones_like(x);z=x
 while n:
  if n&1:y=y*z%Pmod
  z=z*z%Pmod;n//=2
 return y
def mstack(xs,*a,**kw):return M(np.stack([M.cast(x).x for x in xs],*a,**kw),True)
def mbroadcast(x,sh):return M(np.broadcast_to(M.cast(x).x,sh),True)
class Mom:
 __array_priority__=3000
 def __init__(self,m,n,axis=None):self.m=m;self.n=n;self.axis=axis
 def __add__(self,b):return Mom(self.m+b.m,self.n+b.n,self.axis)
 def __truediv__(self,d):return Mom(self.m/d,self.n/d,self.axis)
 def __getitem__(self,k):return Mom(self.m,self.n,k[-1] if isinstance(k,tuple) else k)
 def trig(self,uf):
  e=int(round(2*self.m));assert abs(e-2*self.m)<1e-8
  z=POW[e];zi=POW[-e]
  co=(z+zi)/2;si=(z-zi)/(2j)
  dc=[-self.n*si*n0[nu]for nu in range(4)];ds=[self.n*co*n0[nu]for nu in range(4)]
  if self.axis is not None:co=co[:,self.axis];si=si[:,self.axis];dc=[x[:,self.axis]for x in dc];ds=[x[:,self.axis]for x in ds]
  if uf==np.sin:return J(si,ds)
  if uf==np.cos:return J(co,dc)
  raise RuntimeError(uf)
 def __array_ufunc__(self,uf,method,*args,**kw):
  if uf in [np.sin,np.cos]:return self.trig(uf)
  raise RuntimeError((uf,args))
def energy(p):
 w=3-np.cos(p).sum(-1);sn=np.sin(p)
 if p.m==0:e=M(np.ones(len(K),dtype=np.int64))
 elif abs(p.m)==1:e=OMG
 else:raise RuntimeError(('momentum',p.m))
 return J(e,[(w.v*w.d[nu]+(sn.v*sn.d[nu]).sum(-1))/e for nu in range(4)])
def phase(p,xs):
 # xs positions are exact half integers
 z=M(np.ones((len(K),len(xs)),dtype=np.int64));ex=(2*p.m*xs).astype(int)
 for d in range(4):
  # each exponent differs only across path position
  arr=np.stack([POW[int(m)].x[:,d] for m in ex[:,d]],axis=1);z=z*M(arr,True)
 return J(z,[1j*p.n*z*(xs@n0[nu])for nu in range(4)])
class J:
 __array_priority__=1000
 def __init__(self,v,d=0):
  self.v=M.cast(v)
  self.d=[mbroadcast(x,self.v.shape)for x in d] if isinstance(d,(list,tuple))else [mbroadcast(d,self.v.shape)for _ in range(4)]
 @staticmethod
 def cast(x):return x if isinstance(x,J)else J(x)
 @property
 def T(self):return J(self.v.T,[x.T for x in self.d])
 def __getitem__(self,k):return J(self.v[k],[x[k]for x in self.d])
 def sum(self,*a,**kw):return J(self.v.sum(*a,**kw),[x.sum(*a,**kw)for x in self.d])
 def __neg__(self):return J(-self.v,[-x for x in self.d])
 def __add__(self,b):
  b=J.cast(b);return J(self.v+b.v,[x+y for x,y in zip(self.d,b.d)])
 __radd__=__add__
 def __sub__(self,b):return self+-J.cast(b)
 def __rsub__(self,b):return J.cast(b)+-self
 def __mul__(self,b):
  b=J.cast(b);return J(self.v*b.v,[x*b.v+self.v*y for x,y in zip(self.d,b.d)])
 __rmul__=__mul__
 def __truediv__(self,b):
  b=J.cast(b);iv=b.v.inv();v=self.v*iv
  return J(v,[(x-v*y)*iv for x,y in zip(self.d,b.d)])
 def __rtruediv__(self,b):return J.cast(b)/self
 def __matmul__(self,b):
  b=J.cast(b);return J(self.v@b.v,[x@b.v+self.v@y for x,y in zip(self.d,b.d)])
 def __rmatmul__(self,b):return J.cast(b)@self
 def __pow__(self,n):return J(self.v**n,[n*self.v**(n-1)*x for x in self.d])
 def __array_ufunc__(self,uf,method,*args,**kw):
  if method!='__call__'or kw:raise RuntimeError((uf,method,kw))
  a=[J.cast(x)for x in args]
  if uf==np.add:return a[0]+a[1]
  if uf==np.subtract:return a[0]-a[1]
  if uf==np.multiply:return a[0]*a[1]
  if uf in [np.divide,np.true_divide]:return a[0]/a[1]
  if uf==np.matmul:return a[0]@a[1]
  if uf==np.negative:return -a[0]
  raise RuntimeError((uf,args))
def einsumJ(s,*xs):
 if not any(isinstance(x,J)for x in xs):return meinsum(s,*xs)
 v=[J.cast(x)for x in xs];vs=[x.v for x in v]
 return J(meinsum(s,*vs),[sum(meinsum(s,*(vs[:i]+[x.d[nu]]+vs[i+1:]))for i,x in enumerate(v)if isinstance(xs[i],J))for nu in range(4)])
def stackJ(xs,*a,**kw):
 if not any(isinstance(x,J)for x in xs):return mstack(xs,*a,**kw)
 v=[J.cast(x)for x in xs];return J(mstack([x.v for x in v],*a,**kw),[mstack([x.d[nu]for x in v],*a,**kw)for nu in range(4)])
def zeroslikeJ(x):return np.zeros_like(x.v.x if isinstance(x,J)else x.x if isinstance(x,M)else x)
import numpy as np, itertools as it,sys,math
from numpy import pi
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4,dtype=complex)
G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in sig]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);ep=np.array([[0,1],[-1,0.]])
C=np.block([[-ep,z],[z,ep]]);Ci=np.linalg.inv(C);up=np.linalg.inv(ep)
planes=list(it.combinations(range(4),2)); Fspin=np.array([(G[a]@G[b]@Ci)[:2,:2]for a,b in planes])
def spec(p):
 w=3-np.cos(p).sum(-1); sn=np.sin(p); A=w[...,None,None]*I+1j*einsumJ('...a,aij->...ij',sn,G); E=energy(p); H=ch@A; sg=H/E[...,None,None]
 return E,[(I-sg)/2,(I+sg)/2],(I+ch@sg)/2
def D0(p):return spec(p)[2]
def H1(pin,k,mu,c):
 t=pin[...,mu]+k[...,mu]/2
 return -1j*c*(ch@(np.cos(t)[...,None,None]*G[mu]-1j*np.sin(t)[...,None,None]*I))
def D1(pin,k,mu,c):
 eo,Po,_=spec(pin+k);ei,Pi,_=spec(pin); v=H1(pin,k,mu,c)
 return ch@(Po[0]@v@Pi[1]+Po[1]@v@Pi[0])/(eo+ei)[...,None,None]
def D2ord(pin,k,l,mu,c):
 E=[spec(pin+k+l),spec(pin+l),spec(pin)];a,b=H1(pin+l,k,mu,c),H1(pin,l,mu,c)
 Y=zeroslikeJ(a)
 for r,s,t in it.product(range(2),repeat=3):
  inds=(r,s,t)
  if r==s==t:continue
  minor=1 if sum(inds)==1 else 0;j=inds.index(minor);u,v=[n for n in range(3) if n!=j]
  x=[(2*inds[n]-1)*E[n][0] for n in range(3)]
  d=2*(2*minor-1)/((x[j]-x[u])*(x[j]-x[v]))
  Y=Y+d[...,None,None]*(E[0][1][r]@a@E[1][1][s]@b@E[2][1][t])
 return ch@Y/2
def D2(pin,k,l,mu,c):
 Y=D2ord(pin,k,l,mu,c)+D2ord(pin,l,k,mu,c)
 eo,Po,_=spec(pin+k+l);ei,Pi,_=spec(pin)
 t=pin[...,mu]+(k[...,mu]+l[...,mu])/2
 v=c*c*(ch@(np.cos(t)[...,None,None]*I-1j*np.sin(t)[...,None,None]*G[mu]))
 return Y+ch@(Po[0]@v@Pi[1]+Po[1]@v@Pi[0])/(eo+ei)[...,None,None]
def Djet(pin,ks,mu,c):
 if len(ks)==0:return D0(pin)
 if len(ks)==1:return D1(pin,ks[0],mu,c)
 return D2(pin,ks[0],ks[1],mu,c)

# Quadratic cycle conventional bare B0 K0 R action entries only, no bridge terms.
# 12 gauge, 12 lambda, 12 chi, momentum k/-k. color basis ad(T_a).
def eps3(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)]else -1
AD=np.array([[[eps3(a,c,b)for c in range(3)]for b in range(3)]for a in range(3)],complex)
def sp1(p,k,mu):return D1(p[None,:],k[None,:],mu,1)[0]*1j
def ordsp2(p,k,l,mu,nu):
 # D2ord divided by (-i)^2 to remove color prefactors; distinct mu/nu
 E=[spec((p+k+l)[None,:]),spec((p+l)[None,:]),spec(p[None,:])]
 a=H1((p+l)[None,:],k[None,:],mu,1)[0]*1j
 b=H1(p[None,:],l[None,:],nu,1)[0]*1j
 Y=np.zeros((4,4),complex)
 for rs in it.product(range(2),repeat=3):
  if rs[0]==rs[1]==rs[2]:continue
  minor=1 if sum(rs)==1 else 0;j=rs.index(minor);u,v=[x for x in range(3)if x!=j]
  xx=[(2*rs[d]-1)*E[d][0][0]for d in range(3)]
  dd=2*(2*minor-1)/((xx[j]-xx[u])*(xx[j]-xx[v]))
  Y=Y+dd*(E[0][1][rs[0]][0]@a@E[1][1][rs[1]][0]@b@E[2][1][rs[2]][0])
 return ch@Y/2
def spseag(p,k,l,mu):
 eo,Po,_=spec((p+k+l)[None,:]);ei,Pi,_=spec(p[None,:]);t=p[mu]+(k[mu]+l[mu])/2
 v= -ch@(np.cos(t)*I-1j*np.sin(t)*G[mu]) # color sym AD products, c² removed
 return ch@(Po[0][0]@v@Pi[1][0]+Po[1][0]@v@Pi[0][0])/(eo[0]+ei[0])
def flinear(k):
 kh=2*np.sin(k/2);cs=np.cos(k/2)
 return np.array([[1j*cs[a]*cs[b]*(kh[a]*(d==b)-kh[b]*(d==a))for d in range(4)]for a,b in planes])


from functools import lru_cache
T=-.5j*sig;unit=np.eye(4)
def edgepath(loop):
 x=np.zeros(4);out=[]
 for d,s in loop:out.append((d,s,x+s*unit[d]/2));x=x+s*unit[d]
 return out
clpaths=[[edgepath(z) for z in [[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]] for a,b in planes]
def subsets(S):
 S=tuple(S)
 for j in range(len(S)+1):
  for A in it.combinations(S,j):yield A
def comp(S,A):return tuple(i for i in S if i not in A)
def padd(p,q):return (p[0]+q[0],p[1]+q[1])
def P(p):return Mom(p[0],p[1])
def tag(p,d,c):return (p,int(d),tuple(np.asarray(c,complex)))
def matcol(c):return einsumJ('a,aij->ij',c,AD)
def matfund(c):return einsumJ('a,aij->ij',c,T)
@lru_cache(None)
def Fcoef(tags):
 n=len(tags);S=tuple(range(n));out=[]
 for paths0 in clpaths:
  QQ=np.zeros((len(K),2,2),complex)
  for ee in paths0:
   for ws in [1,-1]:
    ee2=ee if ws==1 else [(d,-sg,mid) for d,sg,mid in ee[::-1]]
    pol={():np.eye(2,dtype=complex)}
    for d,sg,mid in ee2:
     tt=[i for i in S if tags[i][1]==d];vs={i:(sg*np.exp(1j*(P(tags[i][0])@mid)))[:,None,None]*matfund(tags[i][2]) for i in tt};edge={():np.eye(2,dtype=complex)}
     for A in subsets(tt):
      if not A:continue
      z=np.zeros((len(K),2,2),complex)
      for perm in it.permutations(A):
       w=np.eye(2,dtype=complex)
       for i in perm:w=w@vs[i]
       z=z+w
      edge[A]=z/math.factorial(len(A))
     q={}
     for a,x in pol.items():
      for b,y in edge.items():
       if set(a)&set(b):continue
       c=tuple(sorted(a+b));q[c]=q.get(c,0)+x@y
     pol=q
    QQ=QQ+ws*pol.get(S,np.zeros((len(K),2,2),complex))/8
  out.append(-2*einsumJ('aij,bji->ba',T,QQ))
 return stackJ(out,axis=1)
@lru_cache(None)
def S1(pin,kt,mu):return D1(P(pin),P(kt),mu,1)*1j
@lru_cache(None)
def S2(pin,kt,lt,mu,nu):
 p,k,l=P(pin),P(kt),P(lt);E=[spec(p+k+l),spec(p+l),spec(p)]
 a=H1(p+l,k,mu,1)*1j;b=H1(p,l,nu,1)*1j
 Y=zeroslikeJ(a)
 for rs in it.product(range(2),repeat=3):
  if rs[0]==rs[1]==rs[2]:continue
  minor=1 if sum(rs)==1 else 0;j=rs.index(minor);u,v=[x for x in range(3)if x!=j]
  xx=[(2*rs[d]-1)*E[d][0]for d in range(3)]
  dd=2*(2*minor-1)/((xx[j]-xx[u])*(xx[j]-xx[v]))
  Y=Y+dd[:,None,None]*(E[0][1][rs[0]]@a@E[1][1][rs[1]]@b@E[2][1][rs[2]])
 return ch@Y/2
@lru_cache(None)
def SS(pin,kt,lt,mu):
 p,k,l=P(pin),P(kt),P(lt);eo,Po,_=spec(p+k+l);ei,Pi,_=spec(p);t=p[:,mu]+(k[:,mu]+l[:,mu])/2
 v=-ch@(np.cos(t)[:,None,None]*I-1j*np.sin(t)[:,None,None]*G[mu])
 return ch@(Po[0]@v@Pi[1]+Po[1]@v@Pi[0])/(eo+ei)[:,None,None]
@lru_cache(None)
def Dterms(pin,tags):
 if not tags:return [(D0(P(pin)),np.eye(3))]
 k,mu,c=tags[0];CA=matcol(c)
 if len(tags)==1:return [(S1(pin,k,mu),CA)]
 l,nu,b=tags[1];CB=matcol(b)
 out=[(S2(pin,k,l,mu,nu),CA@CB),(S2(pin,l,k,nu,mu),CB@CA)]
 if mu==nu:out.append((SS(pin,k,l,mu),(CA@CB+CB@CA)/2))
 return out
def Dapp(pin,tags,X):return sum(einsumJ('bij,bjtc,dc->bitd',A,X,B) for A,B in Dterms(pin,tags))
def Zapp(pin,tags,X):return (X if not tags else 0)-Dapp(pin,tags,X)
def gammaF(F):return einsumJ('bmc,mij->bcij',F,np.array([G[a]@G[b] for a,b in planes]))
projchi=np.eye(4);eps=np.linalg.inv(C);mu0=3

def polar(vel,FK,RX,d):
 vv=einsumJ('ij,bjt->bit',C@G[d],vel)
 xx=einsumJ('bcij,mjk,bkrc->bmir',C@FK,G,RX)
 return einsumJ('ab,nbi,nmaj->nmij',eps,vv,xx)
Ubase=np.eye(4,dtype=complex)
n0=np.array([1,0,0,0],complex)
def Zinv(p):
 E,_,_=spec(P(p));w=3-np.cos(P(p)).sum(-1);ss=np.sin(P(p))
 return I+1j*einsumJ('ba,aij->bij',ss,G)/(E-w)[:,None,None]

import random,time,sys
def prime(n):
 if n<2:return False
 if n%2==0:return n==2
 for j in range(3,math.isqrt(n)+1,2):
  if n%j==0:return False
 return True
def prime_list(n):
 x=(1<<26)-3;xs=[]
 while len(xs)<n:
  if x%8==5 and prime(x):xs.append(x)
  x-=8
 return xs
def points(n,seed=2):
 global K,POW,OMG
 rng=random.Random(seed);zs=[];os=[]
 while len(zs)<n:
  z0=[rng.randrange(1,Pmod)for _ in range(4)];iz=[inv0(x)for x in z0]
  c=[(a*a+b*b)*inv0(2)%Pmod for a,b in zip(z0,iz)];e1=sum(c)%Pmod;e2=sum(c[a]*c[b]for a,b in planes)%Pmod;o2=(13-6*e1+2*e2)%Pmod
  if o2==0:continue
  o=pow(o2,(Pmod+3)//8,Pmod)
  if o*o%Pmod!=o2:o=o*ii0%Pmod
  if o*o%Pmod!=o2:continue
  o=o if rng.randrange(2)else (-o)%Pmod
  if o in [0,1,Pmod-1] or (o+3-e1)%Pmod==0 or (4-e1)%Pmod==0:continue
  zs.append(z0);os.append(o)
 return np.array(zs,dtype=np.int64),np.array(os,dtype=np.int64)
def setpoints(zs,os):
 global K,POW,OMG
 K=zs;POW={0:M(np.ones_like(K),True),1:M(K,True),-1:M(powarr(K,Pmod-2),True)}
 for k in range(2,9):POW[k]=POW[k-1]*POW[1];POW[-k]=POW[-k+1]*POW[-1]
 OMG=M(os,True)
 return K
def es(zs):
 c=((zs*zs+powarr(zs,Pmod-2)**2)%Pmod)*inv0(2)%Pmod
 return np.stack([sum(fprod(c[:,list(ii)])for ii in it.combinations(range(4),j))%Pmod for j in range(1,5)],axis=1)
def fprod(a):
 z=np.ones(len(a),dtype=np.int64)
 for j in range(a.shape[1]):z=z*a[:,j]%Pmod
 return z
def rankbasis(e,om,D=13):
 pp=[(a,b,c,d)for a in range(D+1)for b in range(D//2+1)for c in range(D//3+1)for d in range(D//4+1) if a+2*b+3*c+4*d<=D]
 qq=[(p,h) for h in [0,1]for p in pp if sum((j+1)*p[j]for j in range(4))<=D-h]
 X=np.stack([powarr(e[:,0],p[0])*powarr(e[:,1],p[1])%Pmod*powarr(e[:,2],p[2])%Pmod*powarr(e[:,3],p[3])%Pmod*powarr(om,h)%Pmod for p,h in qq],axis=1)
 n=X.shape[1];idx=np.arange(len(e))
 for j in range(n):
  r=j+np.flatnonzero(X[j:,j])[0];X[[j,r]]=X[[r,j]];idx[[j,r]]=idx[[r,j]];X[j,j:]=X[j,j:]*inv0(X[j,j])%Pmod
  X[j+1:,j:]=(X[j+1:,j:]-X[j+1:,j,None]*X[j,j:][None,:])%Pmod
 return idx[:n]

# modular exact QR scalar evaluator: source B, gauge, C after exact periodic IBP
q0=(0,0);qq=(0,1);pk=(1,0)
def pneg(p):return (-p[0],-p[1])
def psub(p,q):return padd(p,pneg(q))
def clearall():
 for ff in [Dterms,S1,S2,SS,Fcoef]:ff.cache_clear()
def invsp(pin):
 pp=P(pin);w=3-np.cos(pp).sum(-1);ss=np.sin(pp);omega=energy(pp)
 return I-1j*einsumJ('ba,aij->bij',ss,G)/(omega+w)[:,None,None]
def invspB(pin,q,kappa):return -invsp(padd(pin,q))@S1(pin,q,kappa)@invsp(pin)
def trT(A,tau):
 sl=slice(0,2)if tau==1 else slice(2,4)
 return sum(A[:,i,i] for i in range(0,2)if tau==1)+sum(A[:,i,i]for i in range(2,4)if tau==-1)
def Bone(kappa,chi):
 pp=P(pk);chh=np.cos(pp/2);Kc=invsp(pk)-I;sl=slice(2,4)if chi==-1 else slice(0,2)
 B=J(np.zeros((len(K),2,2),complex))
 for d in range(4):
  T=trT(G[d]@Kc,-chi);E0=S1(q0,pk,d)[:,sl,sl]
  if d==kappa:
   U=S1(q0,padd(pk,qq),d)[:,sl,sl]
   B=B+POW[1][:,d,None,None]*T[:,None,None]*U
  T1=trT(G[d]@invspB(psub(pk,qq),qq,kappa),-chi)
  E1=S2(q0,qq,pk,kappa,d)
  if d==kappa:E1=E1+.5*SS(q0,pk,qq,d)-.5*S1(q0,padd(pk,qq),d)
  B=B+2*chh[:,d,None,None]*(T1[:,None,None]*E0+T[:,None,None]*E1[:,sl,sl])
 return B
def bscalar():
 global n0
 n0=np.eye(4,dtype=complex);clearall()
 B=M(np.zeros(len(K),dtype=np.int64),True)
 for chi in [-1,1]:
  sl=slice(2,4)if chi==-1 else slice(0,2)
  BB=[Bone(kappa,chi)for kappa in range(4)]
  for a,b in planes:
   f=(G[a]@G[b])[sl,sl]
   B=B+meinsum('ij,bji->b',f.conj().T,(BB[b].d[a]-BB[a].d[b])/(2j))/48
 return B
def analytic():
 w=3-np.cos(P(pk)).v.sum(-1);sn=np.sin(P(pk)).v;cs=np.cos(P(pk)).v;om=OMG;dw=om+w
 chh=np.cos(P(pk)/2).v;bhh=np.sin(P(pk)/2).v;hh=2*bhh;hd=(hh*hh).sum(-1)
 Q=meinsum('ba,aij->bij',sn,G);X=Q/dw[:,None,None];om1=sn*(w[:,None]+cs)/om[:,None];dw1=om1+sn
 X1=[cs[:,d,None,None]*G[d]/dw[:,None,None]-Q*dw1[:,d,None,None]/dw[:,None,None]**2 for d in range(4)]
 df=.5*(sn/om[:,None]-w[:,None]*om1/om[:,None]**2)
 def Kder(ka,al):
  c=cs[:,ka,None,None];s=sn[:,ka,None,None];MM=c*(X@G[ka]@X-G[ka])+2*s*X
  return (c*(X1[al]@G[ka]@X)+s*X1[al])/(2*om)[:,None,None]-om1[:,al,None,None]*MM/(4*om**2)[:,None,None]
 def dg(ka,al):
  c=cs[:,ka];ss=sn[:,ka];sa=sn[:,al];ca=cs[:,al]
  return 1j*(-(c*w*ca)[:,None,None]*(G[ka]@G[al])-(c*sa)[:,None,None]*(Q@G[ka])+(ss*ca)[:,None,None]*(Q@G[al]))/(4*om**3)[:,None,None]
 Cc=M(np.zeros(len(K),dtype=np.int64),True);Gc=M(np.zeros(len(K),dtype=np.int64),True)
 for a,b in planes:
  RK=(Kder(b,a)-Kder(a,b))/(2j);RE=(dg(b,a)-dg(a,b))/(2j)
  for chi in [-1,1]:
   sl=slice(2,4)if chi==-1 else slice(0,2);tl=slice(0,2)if chi==-1 else slice(2,4);F=G[a]@G[b]
   for d in range(4):
    Biv=Q@G[d]-sn[:,d,None,None]*I;Fh=-1j*chh[:,d,None,None]*Biv
    U=1j*(chh[:,d,None,None]*(Q@G[d])/dw[:,None,None]+bhh[:,d,None,None]*I)/(om+1)[:,None,None]
    gg0=Fh@RE;gg=sum(gg0[:,i,i] for i in (range(0,2)if chi==-1 else range(2,4)));uu=meinsum('ij,bji->b',F.conj().T[sl,sl],U[:,sl,sl])
    Gc=Gc+gg*uu/hd/12
    W=-1j*df[:,d,None,None]*RK+RE@X1[d]
    for rho in range(4):
     TM=G[rho]@ch@W;T=sum(TM[:,i,i]for i in range(4));f=np.trace(F.conj().T[sl,sl]@(G[rho]@G[d])[sl,sl])
     Cc=Cc+chi*T*f/48
 return Gc,Cc
def evaluate_qr(zs,os):
 setpoints(zs,os);B=bscalar();G,C=analytic();return (B+G+C).x

def basis_eval(e,om,D=13):
 pp=[(a,b,c,d)for a in range(D+1)for b in range(D//2+1)for c in range(D//3+1)for d in range(D//4+1) if a+2*b+3*c+4*d<=D]
 qq=[(p,h) for h in [0,1]for p in pp if sum((j+1)*p[j]for j in range(4))<=D-h]
 X=np.stack([powarr(e[:,0],p[0])*powarr(e[:,1],p[1])%Pmod*powarr(e[:,2],p[2])%Pmod*powarr(e[:,3],p[3])%Pmod*powarr(om,h)%Pmod for p,h in qq],axis=1)
 return qq,X
def numeval(zs,os):
 v=evaluate_qr(zs,os);e=es(zs);o=os;d=(o+3-e[:,0])%Pmod
 num=v*(2*(4-e[:,0])%Pmod)%Pmod*powarr(o,5)%Pmod*powarr((1+o)%Pmod,3)%Pmod*powarr(d,3)%Pmod
 return num
def solve_coeff(X,y):
 X=np.concatenate((X.copy(),y[:,None]),axis=1);n=X.shape[1]-1
 for j in range(n):
  r=j+np.flatnonzero(X[j:,j])[0];X[[j,r]]=X[[r,j]];X[j,j:]=X[j,j:]*inv0(X[j,j])%Pmod
  v=X[:,j].copy();v[j]=0
  X[:,j:]=(X[:,j:]-v[:,None]*X[j,j:][None,:])%Pmod
 return X[:n,-1]
def runfit(p,check=False,terms=None):
 global Pmod,ii0
 Pmod=p;assert prime(p) and p%8==5
 ii0=pow(2,(p-1)//4,p);assert (ii0*ii0+1)%p==0
 zs,om=points(380,seed=p);e=es(zs);idx=rankbasis(e,om,13);zs=zs[idx];om=om[idx];e=e[idx]
 basis,X=basis_eval(e,om);print('PRIME rank',p,len(idx),flush=True);t=time.time()
 nums=[]
 for j in range(0,len(idx),128):nums.append(numeval(zs[j:j+128],om[j:j+128]));print('progress',p,j,flush=True)
 num=np.concatenate(nums)
 if check:
  co=np.array([int(a)*inv0(int(b)%p)%p for a,b in terms],dtype=np.int64)
  assert np.array_equal((X@co)%p,num)
  print("PASS",p,len(idx),time.time()-t,flush=True);return None
 co=solve_coeff(X,num);assert np.array_equal((X@co)%p,num)
 zs1,om1=points(20,seed=p+1);b1,X1=basis_eval(es(zs1),om1);assert np.array_equal((X1@co)%p,numeval(zs1,om1))
 print('FIT',p,time.time()-t,'coeffMax24',int(np.max(np.abs((co*24+p//2)%p-p//2))),flush=True);return basis,co
import json
ps=prime_list(12)
basis,co=runfit(ps[0]);p=ps[0]
num=(co*24+p//2)%p-p//2
from fractions import Fraction
terms=[(Fraction(int(z),24).numerator,Fraction(int(z),24).denominator)for z in num]
candidate={"D":24,"terms":[[list(m),h,int(z)]for (m,h),z in zip(basis,num)if z]}
print("CANDIDATE",json.dumps(candidate,separators=(',',':')),flush=True)
for j in range(1,9):runfit(ps[j],True,terms)
