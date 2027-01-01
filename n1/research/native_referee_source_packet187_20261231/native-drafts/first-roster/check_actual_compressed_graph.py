from fractions import Fraction as F
from random import Random
from itertools import product
from math import factorial
R=Random(432)
def mul(A,B):
 C={}
 for a,x in A.items():
  for b,y in B.items():
   if set(a)&set(b):continue
   c=tuple(sorted(a+b));sg=(-1)**sum(i>j for i in a for j in b)
   C[c]=C.get(c,F(0))+sg*x*y
 return {k:v for k,v in C.items()if v}
def plus(A,B):
 C=A.copy()
 for k,v in B.items():C[k]=C.get(k,F(0))+v
 return {k:v for k,v in C.items()if v}
def scale(s,A):return {k:s*v for k,v in A.items()if s*v}
n=0
for g in range(1,5):
 for trial in range(20):
  D={(p,g+h):F(R.randint(-4,4),5)for p,h in product(range(g),repeat=2)}
  P={():F(1)};E=P.copy()
  for k in range(1,g+1):
   P=mul(P,D);E=plus(E,scale(F(1,factorial(k)),P))
  assert not mul(P,D)
  P2={():F(1)};E2=P2.copy()
  for k in range(1,g+3):
   P2=mul(P2,D);E2=plus(E2,scale(F(1,factorial(k)),P2))
  assert E==E2
  # even graph multiplication commutes with every odd output word.
  for j in range(2*g):
   assert mul(E,{(j,):F(1)})==mul({(j,):F(1)},E)
   n+=1
print('PASS',n,'graph finite exponential and exact even post-Wick multiplication')
