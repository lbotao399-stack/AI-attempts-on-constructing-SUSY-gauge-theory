# Exact pure holomorphic BF SU(2) fan/color and marked coefficients.
from fractions import Fraction as F
from itertools import product
D=range(3)
def eps(a,b,c):
    if len({a,b,c})!=3:return 0
    return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1
def d(a,b):return int(a==b)
def chain(A,x,y):
    if len(A)==1:return eps(A[0],x,y)
    return sum(eps(A[0],x,r)*chain(A[1:],r,y) for r in D)
# b-polynomial (sum b_a^2)^2, D3 tensor linear in b_k.
for k,x,y in product(D,repeat=3):
 C=sum(8*(d(a,b)*d(c,k)+d(a,c)*d(b,k)+d(b,c)*d(a,k))*chain((a,b,c),x,y) for a,b,c in product(D,repeat=3))
 assert C==-40*eps(k,x,y),(k,x,y,C)
for x,y in product(D,repeat=2):
 C=sum(8*(d(a,b)*d(c,f)+d(a,c)*d(b,f)+d(a,f)*d(b,c))*chain((a,b,c,f),x,y) for a,b,c,f in product(D,repeat=4))
 assert C==80*d(x,y)
# b-circle Q1 normalization, from ordered LL fan prefactor, theta coefficient.
assert all(sum(2*chain((a,a),x,y) for a in D)==-4*d(x,y) for x,y in product(D,repeat=2))
# Integrals of simplex monomials for n1, n2, n3 zero displacement, exact.
from math import factorial
for n in (1,2,3):
 z=F(1)
 for j in range(1,n):
  z*=F(1,n-j+1)*F(factorial(1)*factorial(j-1),factorial(j+1))
 z*=F(factorial(n-1),factorial(n+1))
 assert z==F(1,factorial(n)**3*(n+1))
# Immutable LLC Appendix A eq-A-16: δb/δC=-ig.
# (-1)^n i^(n+1)*(-ig)^(n+1) = (-1)^n.
# crossed endpoint term doubles for symmetric input derivative tensor.
pref=lambda n:F((-1)**n,2*32**n*factorial(n)**3*(n+1))
assert pref(1)*2*(-4)==F(1,16) # lower-raised K1 sign, CA=2.
assert pref(2)*2*(-40)==F(-5,3072)
assert pref(3)*2*80==F(-5,1769472)
# One-loop marked b^2 star b^2: i*i product sign, simplex volume1/2.
assert F(-4,32*2)==F(-1,16)
# Exterior monomials for glueball relation. Each generator is indexed (jet,color).
def oddmul(a,b):
 if set(a)&set(b):return 0,()
 inv=sum(x>y for x in a for y in b)
 return (-1)**inv,tuple(sorted(a+b))
def poly(terms):
 out={}
 for c,w in terms:
  m=();s=c
  for i in w:
   ss,m=oddmul(m,(i,));s*=ss
  if s:out[m]=out.get(m,0)+s
 return {k:v for k,v in out.items() if v}
# x=c_+ colors 0..2, y=c_- colors 3..5. Q0/g(c_+-)=-epsilon*x*y.
sx=poly((1,(a,a+3,b,b+3)) for a,b in product(D,repeat=2))
db=poly((-eps(a,b,c)*eps(c,f,g),(a,b+3,f,g+3))
 for a,b,c,f,g in product(D,repeat=5))
assert db=={k:-v for k,v in sx.items()}
print("PASS exact Q1 Q2 Q3 color, fan rational integrals, one-loop marked coefficient, exterior glueball relation")
