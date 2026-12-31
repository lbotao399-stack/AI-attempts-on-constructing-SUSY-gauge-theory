from fractions import Fraction as Q
from itertools import product,combinations
import random
rng=random.Random(73)
d=4
def sites(n):return product(range(n),repeat=d)
def shift(x,mu,k,n):
 y=list(x);y[mu]=(y[mu]+k)%n;return tuple(y)
def interp(A,x,eps,axes,n):
 out=Q(0)
 for bs in product((0,1),repeat=len(axes)):
  y=list(x);w=Q(1)
  for mu,b in zip(axes,bs):
   t=Q(eps[mu],2);w*=t if b else 1-t;y[mu]=(y[mu]+b)%n
  out+=w*A[tuple(y)]
 return out
def curl(A,x,mu,nu,n):
 return A[shift(x,mu,1,n),nu]-A[x,nu]-A[shift(x,nu,1,n),mu]+A[x,mu]
def energy(A,n):
 return sum(curl(A,x,mu,nu,n)**2 for x in sites(n) for mu,nu in combinations(range(d),2))
pairs=list(combinations(range(d),2))
count=0
for n in (2,3,4):
 for _ in range(2):
  A={(x,mu):Q(rng.randrange(-8,9),7) for x in sites(n) for mu in range(d)}
  F={(x,mu,nu):curl(A,x,mu,nu,n) for x in sites(n) for mu,nu in pairs}
  Af={}
  for y in sites(2*n):
   x=tuple(i//2 for i in y);eps=tuple(i%2 for i in y)
   for mu in range(d):
    Af[y,mu]=Q(1,2)*interp({z:A[z,mu] for z in sites(n)},x,eps,[i for i in range(d) if i!=mu],n)
  for x in sites(n):
   y=tuple(2*i for i in x)
   for mu in range(d):assert Af[y,mu]+Af[shift(y,mu,1,2*n),mu]==A[x,mu]
   for mu,nu in pairs:
    assert sum(curl(Af,shift(shift(y,mu,i,2*n),nu,j,2*n),mu,nu,2*n) for i,j in product(range(2),repeat=2))==F[x,mu,nu]
  for y in sites(2*n):
   x=tuple(i//2 for i in y);eps=tuple(i%2 for i in y)
   for mu,nu in pairs:
    assert curl(Af,y,mu,nu,2*n)==Q(1,4)*interp({z:F[z,mu,nu] for z in sites(n)},x,eps,[i for i in range(d) if i not in (mu,nu)],n)
  e=energy(A,n);ef=energy(Af,2*n)
  assert e/4<=ef<=e
  # Arbitrary relative gauge field with designated coarse constraints zero.
  rel={(y,mu):Q(rng.randrange(-8,9),7) for y in sites(2*n) for mu in range(d)}
  for x in sites(n):
   y=tuple(2*i for i in x)
   for mu in range(d):rel[shift(y,mu,1,2*n),mu]=-rel[y,mu]
  shifted=rel.copy()
  # potential accumulates along canonical tree (add odd positions in coordinate order)
  potential={}
  for y in sites(2*n):
   x=tuple(i-i%2 for i in y);z=x;val=Q(0)
   for mu in range(d):
    if y[mu]%2:val+=rel[z,mu];z=shift(z,mu,1,2*n)
   potential[y]=val
  for y in sites(2*n):
   for mu in range(d):shifted[y,mu]=rel[y,mu]-potential[shift(y,mu,1,2*n)]+potential[y]
  assert energy(shifted,2*n)==energy(rel,2*n)
  for y in sites(2*n):
   odd=[mu for mu in range(d) if y[mu]%2]
   if odd:
    mu=max(odd); assert shifted[shift(y,mu,-1,2*n),mu]==0
  for x in sites(n):
   y=tuple(2*i for i in x)
   for mu in range(d):assert shifted[y,mu]+shifted[shift(y,mu,1,2*n),mu]==0
  count+=1
print('PASS',count,'rational periodic hard-two prolongation/curl-energy and exact relative tree-gauge cases')
