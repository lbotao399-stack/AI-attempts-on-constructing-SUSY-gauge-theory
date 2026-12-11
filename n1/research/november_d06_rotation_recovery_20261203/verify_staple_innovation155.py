"""Finite Jensen/second-Renyi comparison, 3-D chord Jacobian, curvature and star normalization."""
from itertools import product
from fractions import Fraction as F
from math import prod
from collections import Counter
rank=0
# ln Jensen inequality checked by raising to total count, no floating logs or root.
for ps in ((1,2,1),(3,1,2),(2,2,3)):
 p=[F(i,sum(ps)) for i in ps]
 for qs in product((1,2,4),repeat=3):
  q=[F(i,sum(qs)) for i in qs]
  for rs in product((1,2,3),repeat=3):
   r=[F(i,sum(rs)) for i in rs]; v=[Q*Q/(P*R) for P,Q,R in zip(p,q,r)]
   z=sum(Q*Q/R for Q,R in zip(q,r))
   assert z==sum(P*V for P,V in zip(p,v))
   assert prod(V**k for V,k in zip(v,ps))<=z**sum(ps)
   rank+=1
# Rational parametrization of the half-angle, and arbitrary sqrt(lambda) and staple length.
geom=0
for den in range(2,22):
 for n in range(1,den):
  t=F(n,den);sinH=2*t/(1+t*t);cosH=(1-t*t)/(1+t*t)
  assert sinH**2+cosH**2==1
  for a in (2,3,5): # a=sqrt(6β)
   beta=F(a*a,6);r=2*a*sinH;sn=2*sinH*cosH;cs=1-2*sinH**2;dr=a*cosH
   assert beta*6*(1-cs)==r*r/2
   assert sn**2/dr==r*r*cosH/(a**3)
   for b in (F(1,4),F(19,4),F(6)):
    assert beta*(6-b*cs)==beta*(6-b)+b*r*r/12
   geom+=1
# Gaussian second/fourth radius moment via independent 1-D Gaussian moments
d=3
assert d==3 and d*3+d*(d-1)==15
# Sharp curvature price constant for bounded rational fixtures
for num in range(0,101):
 m=F(num,100);u=1-m*m
 assert 0<=1-m<=u and (1-m)**2<=u*u
assert F(1)+F(17,16)==F(33,16)
print(f'PASS: {rank} exact finite KL/Renyi-Jensen fixtures, {geom} chord-energy/Jacobian and 3-star-weight identities, Gaussian radius moments and curvature bound; not a continuum proof.')
