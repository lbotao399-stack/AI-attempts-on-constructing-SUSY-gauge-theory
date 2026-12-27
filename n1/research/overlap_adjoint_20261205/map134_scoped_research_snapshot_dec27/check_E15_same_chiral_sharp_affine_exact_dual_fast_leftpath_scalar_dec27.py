import numpy as np
class J:
 __array_priority__=1000
 def __init__(self,v,d=0):self.v=np.asarray(v);self.d=np.broadcast_to(np.asarray(d),self.v.shape)
 @staticmethod
 def cast(x):return x if isinstance(x,J) else J(x)
 @property
 def T(self):return J(self.v.T,self.d.T)
 def __getitem__(self,k):return J(self.v[k],self.d[k])
 def sum(self,*a,**kw):return J(self.v.sum(*a,**kw),self.d.sum(*a,**kw))
 def __neg__(self):return J(-self.v,-self.d)
 def __add__(self,b):
  b=J.cast(b);return J(self.v+b.v,self.d+b.d)
 __radd__=__add__
 def __sub__(self,b):return self+-J.cast(b)
 def __rsub__(self,b):return J.cast(b)+-self
 def __mul__(self,b):
  b=J.cast(b);return J(self.v*b.v,self.d*b.v+self.v*b.d)
 __rmul__=__mul__
 def __truediv__(self,b):
  b=J.cast(b);return J(self.v/b.v,(self.d-(self.v/b.v)*b.d)/b.v)
 def __rtruediv__(self,b):return J.cast(b)/self
 def __matmul__(self,b):
  b=J.cast(b);return J(self.v@b.v,self.d@b.v+self.v@b.d)
 def __rmatmul__(self,b):return J.cast(b)@self
 def __pow__(self,n):return J(self.v**n,n*self.v**(n-1)*self.d)
 def __array_ufunc__(self,uf,method,*args,**kw):
  if method!='__call__' or kw:raise RuntimeError((uf,method,kw))
  a=[J.cast(x) for x in args]
  if uf==np.add:return a[0]+a[1]
  if uf==np.subtract:return a[0]-a[1]
  if uf==np.multiply:return a[0]*a[1]
  if uf==np.divide or uf==np.true_divide:return a[0]/a[1]
  if uf==np.matmul:return a[0]@a[1]
  if uf==np.negative:return -a[0]
  if uf==np.sin:return J(np.sin(a[0].v),np.cos(a[0].v)*a[0].d)
  if uf==np.cos:return J(np.cos(a[0].v),-np.sin(a[0].v)*a[0].d)
  if uf==np.exp:
   v=np.exp(a[0].v);return J(v,v*a[0].d)
  if uf==np.sqrt:
   v=np.sqrt(a[0].v);return J(v,a[0].d/(2*v))
  raise RuntimeError((uf,args))
def einsumJ(s,*xs):
 if not any(isinstance(x,J) for x in xs):return np.einsum(s,*xs)
 v=[J.cast(x) for x in xs];vs=[x.v for x in v]
 return J(np.einsum(s,*vs),sum(np.einsum(s,*(vs[:i]+[x.d]+vs[i+1:])) for i,x in enumerate(v) if isinstance(xs[i],J)))
def stackJ(xs,*a,**kw):
 if not any(isinstance(x,J) for x in xs):return np.stack(xs,*a,**kw)
 v=[J.cast(x) for x in xs];return J(np.stack([x.v for x in v],*a,**kw),np.stack([x.d for x in v],*a,**kw))
def zeroslikeJ(x):return np.zeros_like(x.v if isinstance(x,J) else x)
def solveJ(A,B):
 A=J.cast(A);B=J.cast(B);X=np.linalg.solve(A.v,B.v)
 return J(X,np.linalg.solve(A.v,B.d-A.d@X))

import numpy as np, itertools as it,sys,math
from numpy import pi
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4,dtype=complex)
G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in sig]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);ep=np.array([[0,1],[-1,0.]])
C=np.block([[-ep,z],[z,ep]]);Ci=np.linalg.inv(C);up=np.linalg.inv(ep)
planes=list(it.combinations(range(4),2)); Fspin=np.array([(G[a]@G[b]@Ci)[:2,:2]for a,b in planes])
def spec(p):
 w=3-np.cos(p).sum(-1); sn=np.sin(p); A=w[...,None,None]*I+1j*einsumJ('...a,aij->...ij',sn,G); E=np.sqrt(w*w+(sn*sn).sum(-1)); H=ch@A; sg=H/E[...,None,None]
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
def P(p):return J(p[0]*K,p[1]*np.broadcast_to(n0,K.shape))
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
projchi=np.diag([0,0,1,1]);eps=np.linalg.inv(C[:2,:2]);mu0=3

def polar(vel,FK,RX,d):
 vv=einsumJ('ij,bjt->bit',C@G[d],vel)[:,:2,:]
 xx=einsumJ('bcij,mjk,bkrc->bmir',C@FK,G,RX)[:,:,:2,:]
 return einsumJ('ab,nbi,nmaj->nmij',eps,vv,xx)
Ubase=np.eye(4,dtype=complex)[:,2:]
n0=np.array([1,0,0,0],complex)
def Zinv(p):
 E,_,_=spec(P(p));w=3-np.cos(P(p)).sum(-1);ss=np.sin(P(p))
 return I+1j*einsumJ('ba,aij->bij',ss,G)/(E-w)[:,None,None]
paths2=[]
for m,ppaths in enumerate(clpaths):
 for ed0 in ppaths:
  for ws in [1,-1]:
   ee=ed0 if ws==1 else [(d,-sg,mid) for d,sg,mid in ed0[::-1]]
   for jj,(d,sg,mid) in enumerate(ee):
    for ep0 in [0,1]:
     x=mid+(ep0-.5)*unit[d];terms=[]
     for n,(dd,ss,mid2) in enumerate(ee):
      c0=(ss if n<jj else 0)+(min(0,sg)+ep0 if n==jj else 0)-ss/2
      terms.append((dd,c0,ss,mid2))
     paths2.append((m,d,ws*sg/16,x,terms))
# group vectorized path lists by direction pair
@lru_cache(None)
def patharrays(d,dg):
 a=[z for z in paths2 if z[1]==d];xs=np.array([x for m,d,w,x,t in a]);MW=np.zeros((len(a),6))
 for j,(m,d,w,x,t) in enumerate(a):MW[j,m]=w
 mids=sorted({tuple(y) for m,dd,w,x,t in a for e,c,s,y in t if e==dg})
 M=np.zeros((len(mids),len(a)));N=M.copy()
 for j,(m,d,w,x,t) in enumerate(a):
  for e,c,s,y in t:
   if e==dg:M[mids.index(tuple(y)),j]+=c;N[mids.index(tuple(y)),j]+=s
 return xs,MW,np.array(mids),M,N
@lru_cache(None)
def CLleft(pv,rem,d,dg,a,cv):
 cv=np.array(cv);n=len(rem);xs,MW,mids,M,N=patharrays(d,dg)
 parallel=np.allclose(AD[a]@cv,0);col=cv.copy()
 if parallel and n==1:return np.zeros((len(K),6,3),complex)
 if not parallel:
  for _ in rem:col=AD[a]@col
 elif n==2:col=-col/4
 f=np.exp(1j*(P(pv)@xs.T))
 for i in rem:
  kp=(1 if i==0 else -1)
  f=f*(np.exp(1j*kp*(K@mids.T))@(N if parallel else M))
 return (f@MW)[:,:,None]*col[None,None,:]
@lru_cache(None)
def Flinear_jet0(p,d):
 pp=P(p);kh=2*np.sin(pp/2);cs=np.cos(pp/2)
 return stackJ([1j*cs[:,a]*cs[:,b]*(kh[:,a]*(d==b)-kh[:,b]*(d==a)) for a,b in planes],axis=1)
def Flinear_jet(p,d,ga):return Flinear_jet0(p,d)[:,:,None]*ga[None,None,:]
def one(dg,a,p,q):
 CLleft.cache_clear();Flinear_jet0.cache_clear();Fcoef.cache_clear();Dterms.cache_clear();S1.cache_clear();S2.cache_clear();SS.cache_clear()
 ec=np.eye(3)[2];ga=np.eye(3)[a];AA=AD[a]
 hh=((1,0),(-1,0));hard=(tag(hh[0],dg,ga),tag(hh[1],dg,ga))
 def opens(p):
  rr=[(p,np.broadcast_to(Ubase,(len(K),4,2)),ec)]
  for i in [0,1]:
   ft=padd(p,hh[i]);po=P(ft);pp=P(p)
   wo=3-np.cos(po).sum(-1);wi=3-np.cos(pp).sum(-1);so=np.sin(po);si=np.sin(pp)
   eo=np.sqrt(wo*wo+(so*so).sum(-1));ei=np.sqrt(wi*wi+(si*si).sum(-1))
   X=einsumJ('ba,aij->bij',so,G)/(eo+wo)[:,None,None]
   Y=einsumJ('ba,aij->bij',si,G)/(ei-wi)[:,None,None]
   tt=pp[:,dg]+P(hh[i])[:,dg]/2;cc=np.cos(tt)[:,None,None];bb=np.sin(tt)[:,None,None]
   z=1j*(bb*I+cc*(X@G[dg]-G[dg]@Y)+bb*(X@Y))/(eo+ei)[:,None,None]@Ubase
   rr.append((ft,z,AA@ec))
  return rr
 ou=opens(p);ov=opens(q)
 def pick(itags):return tuple(hard[i] for i in itags)
 def term(Sv,Sr,V,R):
  pv,vv,cv=V;pr,vr,cr=R
  rem=comp((0,1),Sv+Sr);rootX=vr[:,:,:,None]*cr[None,None,None,:];total=np.zeros((len(K),4,2,2),complex)
  # exact left tangent of fundamental clover, commuting background tags
  # phase for perpendicular color is prefix - total/2 + actual endpoint insertion
  for d in range(4):
   FF=CLleft(pv,rem,d,dg,a,tuple(cv))
   FK=gammaF(FF)
   total=total-polar(vv,FK,rootX,d)
  # ordinary F * derivative D. For two same-color hard tags F2 is exactly zero.
  for ii in rem:
   other=comp(rem,(ii,));k0=hh[ii]
   FF=Flinear_jet(k0,dg,ga);FK=gammaF(FF)
   for Hv in subsets(other):
    rest=comp(other,Hv);delta=pv;color=cv
    for i in Hv:delta=padd(delta,hh[i]);color=AA@color
    if not np.any(color):continue
    for d in range(4):
     if not Hv:fac=np.cos(P(pv)[:,d]/2)
     elif d!=dg:continue
     else:fac=.5j*np.sin(P(pv)[:,d]/2)
     vt=tag(delta,d,color);YY=Dapp(pr,(vt,)+pick(rest),rootX)
     total=total+fac[:,None,None,None]*polar(vv,FK,YY,d)
  YY=Dapp(pr,pick(rem),rootX)
  E=-6*einsumJ('bsi,msr,brjc,c->bmij',vv,C@projchi@G,YY,cv)
  return stackJ([total,E],axis=1)
 ts=np.zeros((len(K),2,4,2,2),complex)
 for i,sv in enumerate([(),(0,),(1,)]):
  for j,sr in enumerate([(),(0,),(1,)]):
   if set(sv)&set(sr):continue
   ts=ts+term(sv,sr,ou[i],ov[j]);ss=term(sv,sr,ov[i],ou[j]);ts=ts-J(ss.v.swapaxes(-1,-2),ss.d.swapaxes(-1,-2))
 return ts


Cp=C[2:,2:];Cpi=np.linalg.inv(Cp)
def evaluate(kk):
 global K,n0
 K=kk;A=np.zeros((len(K),2),complex);B=np.zeros((len(K),2),complex)
 for nu in range(4):
  n0=np.eye(4,dtype=complex)[nu];z=np.zeros((len(K),2,4,2,2),complex)
  for dg in range(4):
   for a in [0,2]:
    zz=one(dg,a,(0,1),(0,0))
    z+=(2 if a==0 else 1)*zz.d
  z/=1j
  A+=np.einsum('ij,nbji->nb',Cpi,z[:,:,nu])/8
  for mu in range(4):
   if mu==nu:continue
   B+=np.einsum('ij,nbji->nb',(G[mu]@G[nu])[2:,2:]@Cpi,z[:,:,mu])/24
 return (A-B)/(2*(4*np.sin(K/2)**2).sum(axis=1)[:,None])
if __name__=='__main__':
 import time,collections
 t=time.time();kk=np.array([[.2,.4,.7,.8],[-.2,.4,.7,.8],[.7,.8,.2,.4]])
 print('scalar fixtures',evaluate(kk),'sec',time.time()-t,flush=True)
 for N in [int(x) for x in sys.argv[1:]]:
  t=time.time();vv=(np.arange(N//2)+.5)*2*pi/N;ks=[];ws=[]
  for I0 in it.combinations_with_replacement(range(N//2),4):
   kk=vv[list(I0)];m=math.factorial(4)
   for c0 in collections.Counter(I0).values():m//=math.factorial(c0)
   if len(set(I0))<4:ks.append(kk);ws.append(16*m)
   else:
    ks.append(kk);ws.append(8*m);kk2=kk.copy();kk2[0]*=-1;ks.append(kk2);ws.append(8*m)
  kk=np.array(ks);ww=np.array(ws)
  assert ww.sum()==N**4
  tot=np.zeros(2,complex)
  for j in range(0,len(kk),64):
   a=evaluate(kk[j:j+64]);tot+=(a*ww[j:j+64,None]).sum(axis=0);print('scalar progress',N,j,flush=True)
  print('N scalar dual',N,tot/N**4,'B-E',(tot[0]-tot[1])/N**4,'sec',time.time()-t,flush=True)
