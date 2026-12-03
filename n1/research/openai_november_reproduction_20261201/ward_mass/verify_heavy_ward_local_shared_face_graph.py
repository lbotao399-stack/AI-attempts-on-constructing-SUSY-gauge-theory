import numpy as np





sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
g0=np.diag([1,1,-1,-1]);g=[g0]+[np.block([[0*s,-1j*s],[1j*s,0*s]]) for s in sig];I=np.eye(4)
def skew(u):
 x,y,z=u;return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])


def endpoints(t,S=(0,0,0),i=1):
 return [(t,*S),(t,*(np.asarray(S)+np.eye(3,dtype=int)[i-1]))]
def gp(t,S,i):
 Bs=[];Es=[]
 for j in range(1,4):
  if j==i:continue
  for x in endpoints(t,S,i):
   for sign in [-1,1]:
    z=np.array(x);z[j]+=sign
    Bs.append((tuple(z),g[i]@g[j],sign))
 for x in endpoints(t,S,i):Es.append((x,g[0]@g[i]))
 return Bs,Es
def sumgam(pins,q,factor=1):
 return np.hstack([np.kron(p[1],(factor*p[2]*q[1:]/4).reshape(1,3)) for p in pins])
def sumE(pins,q,factor=1):
 return np.hstack([np.kron(p[1],(factor*q[1:]/4).reshape(1,3)) for p in pins])
S=(0,0,0);A=endpoints(0,S,1); sb=gp(0,S,1)[0]; sp=[e[0]for e in sb]
def lin(n,i):
 J=skew(n)
 return np.block([[np.zeros((12,12)),-np.kron(I-g[i],J)],[np.kron(I+g[i],J),np.zeros((12,12))]])
def Gs(L,R,which):
 def inner(x,y):
  h,*z=np.array(x)-np.array(y);z=np.array(z);s=np.sign(h);k=abs(h)-100
  K=s*g[0]-I
  out=K if which==0 else -3./4*(z@z)*K + 2*sum((zi*gi for zi,gi in zip(z,g[1:])))
  return np.kron((2.**(-k))*out,np.eye(3))
 return np.block([[inner(x,y)for y in R]for x in L])
def asGI(a,scale=1):
 r=scale*a.real; i=scale*a.imag
 assert np.max(np.abs(r-np.rint(r)))==0 and np.max(np.abs(i-np.rint(i)))==0
 return np.rint(r).astype(np.int64),np.rint(i).astype(np.int64)
def gm(x,y):
 xx=max(int(np.max(abs(a)))for a in x); yy=max(int(np.max(abs(a)))for a in y)
 assert 2*x[0].shape[-1]*xx*yy<2**60
 return x[0]@y[0]-x[1]@y[1],x[0]@y[1]+x[1]@y[0]
def gpseq(*xs):
 w=xs[0]
 for v in xs[1:]:w=gm(w,v)
 return w
def scalar(x,y):
 xx=max(int(np.max(abs(a)))for a in x); yy=max(abs(int(v))for v in y)
 assert 2*xx*yy<2**60
 return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
def series(typ,d,e,i,pinSign,S=(0,0,0),T=None):
 if T is None: T=S
 B=endpoints(100+e,S,i)
 pins=gp(100+d,T,i)[0 if typ=='B' else 1]
 r=[p[0]for p in pins]
 rA0,AB0,BA0,Bs1,rs1=[asGI(a,8)for a in [Gs(r,A,0),Gs(A,B,0),Gs(B,A,0),Gs(B,sp,1),Gs(r,sp,1)]]
 val=np.zeros(2,dtype=np.int64)
 for n in np.r_[np.eye(3),-np.eye(3)]:
  AL=asGI(lin(n,1));src=asGI(sumgam(sb,np.r_[0.,n]).conj().T,4)
  for m in np.r_[np.eye(3),-np.eye(3)]:
   BL=asGI(lin(m,i)); pin=asGI(sumgam(pins,np.r_[0.,m],pinSign) if typ=='B' else sumE(pins,np.r_[0.,m],pinSign),4)
   Fb=gpseq(pin,rA0,AL,AB0,BL,Bs1,src)
   K=gpseq(BL,BA0,AL,AB0);tr=tuple(int(np.trace(v))for v in K)
   Fs=scalar(gpseq(pin,rs1,src),tr)
   F=(2*Fb[0]-Fs[0],2*Fb[1]-Fs[1]);assert np.all(F[1].diagonal()==0)
   diag=F[0].diagonal()
   val+=np.array([diag[:2].sum(),-diag[2:].sum()])
 scale=2*8**3*4**2
 assert np.all(val%scale==0)
 return tuple((val//scale).tolist())

cases = [
    (('B',-1,-1,1,1),(0,36864)),
    (('E',-1,0,2,1),(3072,0)),
    (('B',0,0,2,1),(0,0)),
    (('E',0,-1,1,-1),(12288,6144)),
    (('E',1,0,2,-1),(-768,0)),
    (('E',-1,-2,1,-1,(0,2,0)),(98304,49152)),
]
for src in [(0,0,0),(1,0,0)]:
    for sink in [(0,0,0),(1,0,0)]:
        cases.append((('E',1,2,2,1,src,sink),(48,0)))
for args,expected in cases:
    got=series(*args)
    assert got==expected,(args,got,expected)
    print(args,got)
from fractions import Fraction as F
late = F(48,36)*F(2*(36+6),35)
assert late == F(16,5)
up = (F(-64,3)+late-F(3072+98304,36))/2
um = -F(49152,72)
P = 1024*up
delta = -2*(F(1024,3)*um+F(512,3)*up)
assert (up,um,P,delta) == (F(-21256,15),F(-2048,3),F(-21766144,15),F(42737664,45))
print('All Gaussian-integer coefficients and rational wedge constants passed.')

zero=(0,0,0)
for e in [(1,0,0),(0,0,1)]:
    assert series('E',1,2,2,1,zero,e)==(48,0)
    assert series('E',1,2,2,1,e,zero)==(48,0)
sites=[(i,0,j) for i in range(3) for j in range(3)]
for x in sites:
    for y in sites:
        assert series('E',1,2,2,1,x,y)==(48,0)
c0,c1,c2 = F(23,84), F(9,28), F(8,21)
assert (6*c0-2*c1,6*c1-2*c0-c2,6*c2-4*c1)==(1,1,1)
T=4*c0+4*c1+c2
late=8*T
up=(F(-64,3)+late-F(3072+98304,36))/2
P=1024*up
delta=-2*(F(1024,3)*um+F(512,3)*up)
assert (T,late,up,P,delta)==(F(58,21),F(464,21),F(-29560,21),F(-30269440,21),F(59629568,63))
assert F(709,2)<F(1064,3)
print('Four independent affine-axis fixtures and all 81 patch coefficients passed.')


n=28
lower,upper=F(n*n,2+F(4,n)),F(n*n,2)
u=lambda total: (8*total-F(8512,3))/2
assert (lower,upper)==(F(5488,15),F(392))
assert (u(lower),u(upper))==(F(224,5),F(448,3))
assert 0<u(lower)<=u(upper)<F(4096,3)
print("Exact connected 28x28 sign-reversal bounds passed.")
