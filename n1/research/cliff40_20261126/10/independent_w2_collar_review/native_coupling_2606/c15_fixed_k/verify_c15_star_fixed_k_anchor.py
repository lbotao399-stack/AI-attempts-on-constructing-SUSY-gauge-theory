from itertools import product, combinations
from fractions import Fraction as F
from math import factorial,isqrt
pts=list(product((0,1),repeat=4)); I=(1,0,0,0); T=(0,0,0,1)
basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def mul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def flip(x,a):return tuple(y^(i==a) for i,y in enumerate(x))
def trans(m):return tuple(zip(*m))
def A(l,r): return trans([mul(mul(l,b),r) for b in basis])
def mm(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
def add(a,b):return tuple(tuple(x+y for x,y in zip(r,t)) for r,t in zip(a,b))
def trace(m):return sum(m[i][i] for i in range(4))
def W(x,a):return T if a==0 and x[0]==0 else I
def V(x,a):return T if a==1 and x[1:]==(0,0,0) else I
G={}; ds=[]
for x in pts:
 for a in range(4):
  if x[a]: continue
  y=flip(x,a)
  g=add(A(V(x,a),inv(W(x,a))),trans(A(V(y,a),inv(W(y,a)))))
  d=trace(mm(trans(g),g))//4
  assert mm(trans(g),g)==tuple(tuple(d*x for x in row) for row in A(I,I))
  G[x,y]=g;G[y,x]=trans(g);ds.append(d)
assert ds.count(2)==10 and ds.count(4)==22
def faces(a,b):
 for x in pts:
  if x[a] or x[b]: continue
  y=flip(x,a); z=flip(y,b); w=flip(x,b)
  yield [(x,y),(y,z),(z,w),(w,x)]
def prod0(xs):
 out=1
 for x in xs: out*=x
 return out
m2=F(sum(ds),4)
m4=sum(F(d*d,8) for d in ds)+6*sum(F(d*e,16) for d,e in combinations(ds,2))
hist={}
for a,b in combinations(range(4),2):
 vals=[]
 for edges in faces(a,b):
  g=A(I,I)
  for e in edges:g=mm(g,G[e])
  vals.append(trace(g))
 m4+=24*F(sum(vals),4**4);hist[a,b]=vals
print('m2 m4',m2,m4,'face traces',hist)
# Native centered S3 exponential integral Z(s)=sum (s²/4)^k/k!/(k+1)!.
lo=F(693147180559,10**12); hi=F(693147180560,10**12)
# 2 atanh(1/3), exact tails.
z0=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(16))
assert lo<z0<z0+F(9,4*33*3**33)<hi
def Zsq(u):
 ans=sum(u**k/F(factorial(k)*factorial(k+1)) for k in range(20))
 term=u**20/F(factorial(20)*factorial(21))
 return ans+term/(1-u/(21*22))
cs_sq=1
for a,b in ((0,2),(1,3)):
 for edges in faces(a,b):
  d=sorted(trace(mm(trans(G[e]),G[e]))//4 for e in edges)
  cs_sq*=prod0(Zsq(4*hi**2*t) for t in d[:2])*prod0(Zsq(hi**2*t)**2 for t in d[2:])
# z expansion: odd vanish by checkerboard, all even nonnegative; use order four.
lb=1+lo**2*m2/2+lo**4*m4/24
print('lower',float(lb),'upper',float(cs_sq)**.25)
assert lb>F(17)
assert m2==27 and m4==2257
assert lb>29 and cs_sq<2166875**4
print('PASS 29<Kbar(T^7)<2166875')
def Zlo(u):return sum(u**k/F(factorial(k)*factorial(k+1)) for k in range(20))
rlo=Zlo(lo**2)/Zsq(hi**2/2)
rhi=Zsq(hi**2)/Zlo(lo**2/2)
assert F(112,100)<rlo<rhi<F(1121,1000)
assert rhi**2<2 and rlo**8>F(2479,1000)
print('PASS Kbar(I-plane)/Kbar(T-plane)>2.479 with marked V unchanged')
