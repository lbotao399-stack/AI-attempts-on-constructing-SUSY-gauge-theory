"""Exact rational SU2 force orientation and common carrier algebra controls."""
from fractions import Fraction as Q
from random import Random
from sympy import Matrix, I, eye
from itertools import product
rng=Random(143189)
# Quaternion realization U=q0 I + q1 E1 + q2 E2 + q3 E3, E=-i sigma.
def mul(a,b):
 w,x,y,z=a;u,v,s,t=b
 return (w*u-x*v-y*s-z*t, w*v+x*u+y*t-z*s, w*s-x*t+y*u+z*v, w*t+x*s-y*v+z*u)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
one=(Q(1),Q(0),Q(0),Q(0))
def su2():
 x=[Q(rng.randrange(-4,5),5) for i in range(3)]
 t=sum(y*y for y in x);return tuple([(1-t)/(1+t)]+[2*y/(1+t) for y in x])
def chain(xs):
 z=one
 for x in xs:z=mul(z,x)
 return z
n=0
for _ in range(80):
 u=[su2() for k in range(4)]
 for bits in product((1,-1), repeat=4):
  factors=[v if s==1 else conj(v) for v,s in zip(u,bits)]
  for k,s in enumerate(bits):
   A=chain(factors[:k]); B=chain(factors[k+1:])
   for a in range(1,4):
    T=tuple(Q(1,2) if j==a else Q(0) for j in range(4))
    if s==1:
     actual=-4*chain([A,T,u[k],B])[0];C=chain([u[k],B,A])
    else:
     actual=4*chain([A,conj(u[k]),T,B])[0];C=chain([B,A,conj(u[k])])
    # −2 tr(T K_C)=2*C[a], actual physical coefficient in T_a basis.
    expected=s*2*C[a]
    assert actual==expected
    n+=1
# Independent noncommutative mean/linearization and covariance skew tests.
m=0
for _ in range(240):
 def mat():return Matrix([[Q(rng.randrange(-5,6),7) for j in range(3)] for i in range(3)])
 L,K0,K1,dL,dK,bar=map(lambda _:mat(),range(6))
 assert L*K1-K0*bar==L*(K1-bar)+(L-K0)*bar
 assert L*K0+dL*K0+L*dK-L*bar==L*(K0+dK-bar)+dL*K0
 C=mat();C=C+C.T; A=mat();B=mat()
 assert A*C*B.T==(B*C*A.T).T
 m+=1
print('PASS',n,'exact signed SU2 force occurrence controls,',m,'matrix mean/linearization and covariance symmetry controls')
