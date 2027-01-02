from fractions import Fraction as F
from itertools import permutations,product,combinations
from random import Random
r=Random(20270102);n=5
Z=(F(0),)*3;ONE=(F(1),*Z)
def mul(a,b):
 x=a[1:];y=b[1:]
 return (a[0]*b[0]-sum(u*v for u,v in zip(x,y)),*(a[0]*y[i]+b[0]*x[i]-x[(i+1)%3]*y[(i+2)%3]+x[(i+2)%3]*y[(i+1)%3] for i in range(3)))
def inv(a):return (a[0],*(-v for v in a[1:]))
def adj(a,b):return mul(mul(a,b),inv(a))
def shift(x,i,s):return tuple((a+s*(j==i))%n for j,a in enumerate(x))
def add(x,y):return tuple((a+b)%n for a,b in zip(x,y))
def sub(x,y):return tuple((a-b)%n for a,b in zip(x,y))
sites=list(product(range(n),repeat=4))
U={}
for x in sites:
 for i in range(4):
  v=[F(0)]*3;v[r.randrange(3)]=r.choice([-1,1])*F(4,5);U[x,i]=(F(3,5),*v)
def route(U,x,p):
 v=ONE;reads=[]
 for i,s in p:
  y=shift(x,i,s);e=(x,i) if s==1 else (y,i)
  reads.append(e);v=mul(v,U[e] if s==1 else inv(U[e]));x=y
 return x,v,reads
def loop(i,j):return [(i,1),(j,1),(i,-1),(j,-1)]
def based(x,p,ij):
 y,v,rr=route(U,x,p);_,q,pr=route(U,y,loop(*ij));return adj(v,q)[1:],set(rr+pr)
def endpoints(x,rs):
 return {x}|{a for a,i in rs}|{shift(a,i,1) for a,i in rs}
def flagreads(X):
 reads=set()
 for x in X:
  for i,j in combinations(range(4),2):
   for a,b in product([0,1],repeat=2):
    y=shift(shift(x,i,-a),j,-b)
    _,_,rs=route(U,y,loop(i,j));reads.update(rs)
 return reads
cnt=0
for perm in permutations(range(4)):
 for signs in product([-1,1],repeat=4):
  p=(3,1,4,2)
  def h0(x):
   y=[0]*4
   for i in range(4):y[perm[i]]=signs[i]*x[i]%n
   return tuple(y)
  def hp(x):return add(p,h0(sub(x,p)))
  def hroute(P):return [(perm[i],signs[i]*s) for i,s in P]
  x=r.choice(sites);old=[(r.randrange(4),r.choice([-1,1])) for _ in range(3)]
  i,j=r.sample(range(4),2);i,j=sorted((i,j))
  mapped=hroute(loop(i,j))
  pref=(0 if signs[j]==1 else 3) if signs[i]==1 else (1 if signs[j]==1 else 2)
  P=hroute(old)
  z=h0(x);y=hp(x)
  # Actual physical raw signed field pulled route:
  a,T,_=route(U,y,P);_,Q,_=route(U,a,mapped);direct=adj(T,Q)[1:]
  axes=tuple(sorted((perm[i],perm[j])))
  b,reads=based(y,P+mapped[:pref],axes)
  s=signs[i]*signs[j]*(1 if perm[i]<perm[j] else -1)
  assert direct==tuple(s*v for v in b)
  # Exact root-shift of all old path/read/mask geometry.
  _,rs0=based(z,P+mapped[:pref],axes)
  delta=sub(y,z);Xt=endpoints(y,reads);X0=endpoints(z,rs0)
  assert reads=={(add(a,delta),i) for a,i in rs0}
  assert Xt=={add(a,delta) for a in X0}
  assert flagreads(Xt)=={(add(a,delta),i) for a,i in flagreads(X0)}
  cnt+=4
# determinant ordered words retain all repetitions and signs
A=[[F(1,5),F(2,7)],[F(-1,3),F(3,11)]]
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
P=A
for k in range(5):
 for i,j in product(range(2),repeat=2):
  total=0
  for w in product(range(2),repeat=k):
   path=(i,)+w+(j,)
   x=F(1)
   for a,b in zip(path,path[1:]):x*=A[a][b]
   total+=x
  assert total==P[i][j];cnt+=1
 P=mm(P,A)
print("PASS",cnt,"exact physical affine C root/prefix/read/mask and ordered determinant checks")
