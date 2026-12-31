"""Exact Laurent regrouping and nonlinear normalized saddle coordinate controls."""
from itertools import product
from random import Random
from math import factorial
from sympy import symbols, Poly, Rational as Q, expand
rng=Random(1431938)
n=0
for i,j,l,d in product(range(8), repeat=4):
 c=int(i==0)+int(l==0);z=max(i-1,0)+j+max(l-1,0)+d
 assert z-c==i+j+l+d-2
 if (z-c)%2==0 and z>2 and z-c<=2:
  assert (z,c) in ((3,1),(4,2))
 n+=1
# Scalar local saddle model, NOT physical gauge integration; exact formal
# Gaussian coefficients under nonlinear coordinate change including Jacobian.
e,y,x=symbols('e y x')
def trunc(f,K=4):
 return sum(c*e**a*y**b for (a,b),c in Poly(expand(f),e,y).terms() if a<=K)
def exptr(f,K=4):
 a=1;s=1
 for k in range(1,K+1):a=trunc(a*f)/k;s+=a
 return trunc(s)
def moment(k):
 if k%2:return 0
 z=1
 for a in range(1,k,2):z*=a
 return z
def gauss(f):return expand(sum(c*e**a*moment(b) for (a,b),c in Poly(trunc(f),e,y).terms()))
def ratio(a,b):
 assert b.subs(e,0)==1
 t=b-1;return expand(trunc(a*sum(trunc((-t)**k) for k in range(5))))
checks=0
for _ in range(20):
 H=x*x/2+Q(rng.randrange(-2,3),7)*x**3+Q(rng.randrange(1,5),11)*x**4
 W=1+Q(rng.randrange(-3,4),5)*x+Q(rng.randrange(-2,3),7)*x*x
 O=sum(Q(rng.randrange(-4,5),5)*x**k for k in range(5))
 f=x+Q(rng.randrange(-2,3),5)*x*x+Q(rng.randrange(-2,3),7)*x**3
 vals=[]
 for g in (x,f):
  A=trunc((expand(H.subs(x,g).subs(x,e*y))-e**2*y*y/2)/e**2)
  weight=trunc(exptr(-A)*W.subs(x,g).subs(x,e*y)*g.diff(x).subs(x,e*y))
  b=gauss(weight);a=gauss(trunc(weight*O.subs(x,g).subs(x,e*y)))
  vals.append(ratio(a,b))
 assert vals[0]==vals[1] and all(vals[0].coeff(e,k)==0 for k in (1,3));checks+=1
print('PASS',n,'exact Laurent grade/mean counts,',checks,'normalized nonlinear-coordinate Gaussian parity controls')
