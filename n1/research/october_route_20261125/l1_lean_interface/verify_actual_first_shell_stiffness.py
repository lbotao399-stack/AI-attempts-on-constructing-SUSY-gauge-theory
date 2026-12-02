"""Exact finite checks for scalar/geometry/Wick reductions in stiffness theorem.
No sampled gauge integral, no numerical asymptotic/Lean evidence."""
from fractions import Fraction as F
from random import Random
from itertools import product, combinations
from collections import Counter
rng=Random(123)
checks=0
def check(cond):
 global checks
 assert cond
 checks+=1
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,x): return [dot(r,x) for r in A]
def tr(A): return list(zip(*A))
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def scale(a,q): return [q*x for x in a]
def solve(A,b):
 R=[list(map(F,r))+[F(v)] for r,v in zip(A,b)]; n=len(R)
 for i in range(n):
  j=next(j for j in range(i,n) if R[j][i])
  R[i],R[j]=R[j],R[i]
  z=R[i][i]; R[i]=[x/z for x in R[i]]
  for j in range(n):
   if i!=j:
    z=R[j][i];R[j]=[x-z*y for x,y in zip(R[j],R[i])]
 return [r[-1] for r in R]
for _ in range(300):
 n=rng.randint(1,5); p=F(rng.randint(1,8),rng.randint(1,8))
 A=[[F(rng.randint(-4,4)) for _ in range(n)] for _ in range(n+1)]
 A += [[F(i==j) for j in range(n)] for i in range(n)]
 P=[[F(rng.randint(-4,4)) for _ in range(n)] for _ in range(3)]
 H=[[dot(a,b)+p*dot(c,d) for b,d in zip(tr(A),tr(P))] for a,c in zip(tr(A),tr(P))]
 v=[F(rng.randint(-5,5)) for _ in P]
 b=scale(mv(tr(P),v),p); x=solve(H,b)
 q=lambda u: dot(mv(A,u),mv(A,u))+p*dot(sub(mv(P,u),v),sub(mv(P,u),v))
 k=p*dot(v,v)-dot(b,x)
 check(q(x)==k and k>=0)
 y=[F(rng.randint(-5,5)) for _ in x]
 check(q(y)==k+dot(sub(y,x),mv(H,sub(y,x))))
 d,a,b,C,K=[F(rng.randint(0,20),rng.randint(1,5)) for _ in range(5)]
 d=min(d,C*a+K*b)
 check(d*d<=(C*C+K*K/p)*(a*a+p*b*b))
# Exact white Gaussian Wick formulas, by moments.
def odd_df(n):
 if n==0: return 1
 if n%2: return 0
 z=1
 for k in range(1,n,2):z*=k
 return z
def moment(indices,n):
 c=Counter(indices)
 z=1
 for i in range(n):z*=odd_df(c[i])
 return z
for _ in range(100):
 n=rng.randint(1,5);z=[F(rng.randint(-5,5),rng.randint(1,4)) for _ in range(n)]
 M=sum(z[i]*z[j]*moment([i,j],n) for i,j in product(range(n),repeat=2))
 Q=sum(z[i]*z[j]*moment([i,j,k,k],n) for i,j,k in product(range(n),repeat=3))/2
 check(Q-M*F(n,2)==dot(z,z))
# exact periodic coarse/fine straight paths and plaquette fillings.
def sites(n,d):return product(range(n),repeat=d)
def step(x,k,h,n):
 y=list(x);y[k]=(y[k]+h)%n;return tuple(y)
def embed(x,L):return tuple(L*i for i in x)
def curl(U,x,i,j,n):
 return U[x,i]+U[step(x,i,1,n),j]-U[step(x,j,1,n),i]-U[x,j]
for n,L,d in [(2,3,4),(3,3,2),(4,3,3)]:
 nf=n*L
 U={(x,i):rng.randrange(-10,11) for x in sites(nf,d) for i in range(d)}
 W={(x,i):sum(U[step(embed(x,L),i,k,nf),i] for k in range(L)) for x in sites(n,d) for i in range(d)}
 seen=Counter()
 for x in sites(n,d):
  for i,j in combinations(range(d),2):
   loc=[step(step(embed(x,L),i,k,nf),j,l,nf) for k,l in product(range(L),repeat=2)]
   check(curl(W,x,i,j,n)==sum(curl(U,y,i,j,nf) for y in loc))
   seen.update((y,i,j) for y in loc)
 check(max(seen.values())==1)
# exact combined periodic sine/cosine at n=4, all coarse sites.
n=4;d=4
co=(1,0,-1,0);si=(0,1,0,-1)
for a,b in product(range(d),repeat=2):
 if a==b:continue
 Pcos={(x,i):co[x[b]] if i==a else 0 for x in sites(n,d) for i in range(d)}
 Psin={(x,i):si[x[b]] if i==a else 0 for x in sites(n,d) for i in range(d)}
 val=sum(curl(Pcos,x,i,j,n)**2+curl(Psin,x,i,j,n)**2 for x in sites(n,d) for i,j in combinations(range(d),2))
 check(val==2*n**d)
print(f"PASS: {checks} exact rational/integer controls (Schur, weighted curl, Gaussian Wick, actual straight filling, profile geometry).")
print("Geometry controls use small periodic test tori; not original Branches/margins or physical integration.")
