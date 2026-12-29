import numpy as np,sys
I=1j
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]
Z=np.zeros((2,2),complex);Id2=np.eye(2,dtype=complex)
G=np.array([np.block([[Z,-1j*a],[1j*a,Z]]) for a in sig]+[np.block([[Z,Id2],[Id2,Z]])])
Id=np.eye(4,dtype=complex)
n=np.array([-1j,-1,0,0]);m=np.array([0,0,1j,-1]);pn=np.array([1j/2,-1/2,0,0]);pm=np.array([0,0,-1j/2,-1/2])
def gam(x):return np.einsum('...i,ijk->...jk',x,G)
LIM=(1,2)
def indices():
 return [(i,j) for i in range(LIM[0]+1) for j in range(LIM[1]+1)]
class J:
 __array_priority__=10000
 def __init__(self,a):self.a=a
 @staticmethod
 def C(x):
  x=np.asarray(x,dtype=complex)
  return J({(0,0):x})
 @staticmethod
 def make(x):return x if isinstance(x,J) else J.C(x)
 def __add__(self,o):
  o=J.make(o); z=self.a.copy()
  for k,v in o.a.items():z[k]=z[k]+v if k in z else v
  return J(z)
 __radd__=__add__
 def __neg__(self):return J({k:-v for k,v in self.a.items()})
 def __sub__(self,o):return self+(-J.make(o))
 def __rsub__(self,o):return -self+o
 def op(self,o,m):
  o=J.make(o);z={}
  for (i,j),a in self.a.items():
   for (k,l),b in o.a.items():
    d=(i+k,j+l)
    if d[0]>LIM[0] or d[1]>LIM[1]:continue
    v=a@b if m else a*b
    z[d]=z[d]+v if d in z else v
  return J(z)
 def __mul__(self,o):return self.op(o,False)
 def __rmul__(self,o):return J.make(o).op(self,False)
 def __matmul__(self,o):return self.op(o,True)
 def ana(self,f,df,d2f,d3f):
  x=self.a[(0,0)];h=J({k:v for k,v in self.a.items() if k!=(0,0)})
  z=J.C(f(x));z=z+h*df(x)
  if LIM[0]+LIM[1]>=2:z=z+h*h*d2f(x)/2
  if LIM[0]+LIM[1]>=3:z=z+h*h*h*d3f(x)/6
  return z
 def sin(self):return self.ana(np.sin,np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x))
 def cos(self):return self.ana(np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x),np.sin)
 def sqrt(self):return self.ana(np.sqrt,lambda x:1/(2*np.sqrt(x)),lambda x:-1/(4*x**1.5),lambda x:3/(8*x**2.5))
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3,lambda x:-6/x**4)
 def __truediv__(self,o):
  return self*(o.inv() if isinstance(o,J) else 1/o)
 def fn(self,f):return J({k:f(v) for k,v in self.a.items()})
def scal(s):return s.fn(lambda v:v[...,None,None])
def gJ(s):return s.fn(gam)
def data(p,mode='none'):
 s=p.sin();W=(1-p.cos()).fn(lambda v:v.sum(axis=-1))-1; ss=(s*s).fn(lambda v:v.sum(axis=-1));o=(W*W+ss).sqrt()
 A=scal(W)*Id+1j*gJ(s);Ah=scal(W)*Id-1j*gJ(s);V=A/scal(o)
 if mode=='hard':
  den=o+W;alt=ss/(o-W);mask=np.real(W.a[(0,0)])<0
  den=J({k:np.where(mask,alt.a.get(k,0),den.a.get(k,0)) for k in set(alt.a)|set(den.a)})
  U=Id-1j*gJ(s)/scal(den)
 elif mode=='ext':U=Id+1j*gJ(s)/scal(o-W)
 else:U=None
 return A,Ah,o,V,U
def f1(a,b):return -(a*b*(a+b)).inv()
def f2(a,b,c):return (a+b+c)/(a*b*c*(a+b)*(a+c)*(b+c))
def L(p,r,nu):
 z=(p+r).fn(lambda a:a[...,nu])/2
 return scal(z.cos())*G[nu]-1j*scal(z.sin())*Id, -scal(z.cos())*G[nu]-1j*scal(z.sin())*Id
def V2ordered(p,r,q,P,R,Q,nu,mu):
 Ap,Aph,op,_,_=P;Ar,Arh,orr,_,_=R;Aq,Aqh,oq,_,_=Q
 X,Xh=L(p,r,nu);Y,Yh=L(r,q,mu)
 Xk=Xh@Ar+Aph@X;Yk=Yh@Aq+Arh@Y
 if nu==mu:
  z=(p+q).fn(lambda a:a[...,nu])/2
  XY=(-scal(z.cos())*Id+1j*scal(z.sin())*G[nu])/2
  XYh=(-scal(z.cos())*Id-1j*scal(z.sin())*G[nu])/2
 else:XY=J.C(np.zeros((4,4),complex));XYh=XY
 XYk=XYh@Aq+Aph@XY+Xh@Y
 V2=XY/scal(oq)+(X@Yk)*scal(f1(orr,oq))+(Ap@XYk)*scal(f1(op,oq))+(Ap@Xk@Yk)*scal(f2(op,orr,oq))
 return V2/2
def D1mat(p,r,P,R,nu):
 X,Xh=L(p,r,nu)
 return (X-P[3]@Xh@R[3])/(2*scal(P[2]+R[2]))

import itertools
axes=np.eye(4)
def eps(a,b,c):return 0 if len({a,b,c})<3 else (1 if (b-a)%3==1 else -1)
def path(mu,nu,base=None):
 x=np.zeros(4) if base is None else np.array(base,dtype=float);out=[]
 for a,sg in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  out.append((a,sg,x+sg*axes[a]/2));x=x+sg*axes[a]
 return out
def clover(mu,nu):
 for a,b in [(0,0),(-1,0),(-1,-1),(0,-1)]:
  es=path(mu,nu,a*axes[mu]+b*axes[nu])
  roots=[x-sg*axes[ax]/2 for ax,sg,x in es]
  i=next(i for i,r in enumerate(roots) if np.all(r==0))
  yield es[i:]+es[:i]
from collections import defaultdict
def records():
 fg=defaultdict(list);kg=defaultdict(list)
 for mu in range(4):
  for nu in range(mu+1,4):
   w=n[mu]*m[nu]-n[nu]*m[mu]
   if w!=0:
    for es in clover(mu,nu):
     for i in range(4):
      a,sa,x=es[i]
      for j in range(i+1,4):
       b,sb,y=es[j]
       fg[a,b].append((w*sa*sb/4,-x,y-x))
       fg[b,a].append((-w*sa*sb/4,-y,x-y))
   es=path(mu,nu)
   for ijk in itertools.combinations(range(4),3):
    ee=[es[j] for j in ijk]
    for perm in itertools.permutations(range(3)):
     ee2=[ee[perm.index(j)] for j in range(3)]
     (a,sa,x),(b,sb,y),(c,sc,z)=ee2
     kg[a,b,c].append((eps(*perm)*sa*sb*sc,y-x,z-x))
 return fg,kg
FG,KG=records()
def expj(z):return z.ana(np.exp,np.exp,np.exp,np.exp)
def row(rec,k,l):
 if not rec:return J.C(np.zeros(len(k),complex))
 return sum(w*np.exp(1j*(k@x))*expj(1j*l.fn(lambda v:v@y)) for w,x,y in rec)
def gauge(k,l):
 pg=l+k
 h=2*pg.fn(lambda v:v/2).sin();ch=pg.fn(lambda v:v/2).cos()
 Kp=(h*h).fn(lambda a:a.sum(axis=-1));hk=2*np.sin(k/2);ck=np.cos(k/2)
 K=(hk*hk).sum(axis=1);sn=np.sin(k)@n;sm=np.sin(k)@m
 G0=-1j*ck*(sn[:,None]*m-sm[:,None]*n)/K[:,None]
 G1={}
 for a in range(4):
  for c in range(4):
   f=-row(FG[a,c],k,l)
   for b in range(4):
    w=row(KG[a,b,c],k,l)
    if a==c:w=w+2j*ck[:,a]*hk[:,b]
    if b==c:w=w+2j*h.fn(lambda v:v[...,a])*ch.fn(lambda v:v[...,b])
    f=f-w*G0[:,b]
   G1[a,c]=f/Kp/2 # background half to use same stripped spin generator T rather than 2T
 return G1
def evalpair(k,q0,d,e):
 global LIM
 degrees=[0,1,2];dirs=[pm,pm,pn];slots=[3,3,2]
 dd,ee=degrees[d],degrees[e];LIM=(dd,ee)
 qa={(0,0):q0};la={(0,0):np.zeros(4,complex)}
 if dd:qa[1,0]=dirs[d]
 if ee:la[0,1]=dirs[e]
 q=J(qa);l=J(la);p=q+l+k
 P,Q=data(p,'hard'),data(q,'ext')
 DP=P[-1];IQ=Q[-1].fn(lambda a:a[:,slots[d]])
 sn=np.sin(k)@n;sm=np.sin(k)@m;cN=-1j*sn;cM=-1j*sm;sN=1j*p.sin().fn(lambda a:a@n)
 Gmix=gauge(k,l)
 sm=J.C(np.zeros(len(k),complex))
 for a in range(4):
  out=-(DP@D1mat(p,q,P,Q,a)@IQ)
  z2=out.fn(lambda a:a[:,2]);z3=out.fn(lambda a:a[:,3])
  # output color epsilon_{A D e} times spin T_A=[T_D,T_e], exact prior color difference 1/3-1/6
  z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
  for c in range(4):
   b=G[c,1,slots[e]]
   if b!=0:sm=sm+z*Gmix[a,c]*b
 return (-1j)**(dd+ee)*sm.a.get((dd,ee),np.zeros(len(k),complex))
def ev(N):
 q0=np.pi/N*np.ones(4);sm=np.zeros(4,complex);ii=np.arange(1,N**4)
 for off in range(0,len(ii),512):
  j=ii[off:off+512];ix=np.stack([(j//N**a)%N for a in range(4)],axis=1);k=2*np.pi*np.where(ix<=N//2,ix,ix-N)/N
  for z,(d,e) in enumerate([(1,2),(2,1),(0,2),(2,0)]):sm[z]+=evalpair(k,q0,d,e).sum()
 return sm/N**4
if __name__=='__main__':
 for N in map(int,sys.argv[1:]):
  x=ev(N);print('N',N,'gauge mix',x,'total',x.sum(),flush=True)
