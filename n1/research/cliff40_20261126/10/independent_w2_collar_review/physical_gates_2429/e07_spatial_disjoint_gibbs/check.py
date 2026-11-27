from fractions import Fraction as F
from itertools import product
from math import factorial
import json
alpha=F(81,100); mu=F(757,1000)
B=8*(sum(alpha**(4*t) for t in range(6))+alpha**5*mu**2)
b=F(15)
assert B>b
# lambda(b)*exp(b)=2 I1(b)/b, exact positive partial sums.
z=b/2; M=z
for j in range(1,65):
 z*=b*b/F(4*j*(j+1)); M+=z
M*=2/b
sites=list(product(range(6),repeat=3))
def f(x,i):
 y=list(x); y[i]=(y[i]+1)%6; return tuple(y)
def edges(x,i,j): return {(x,i),(f(x,i),j),(f(x,j),i),(x,j)}
faces={(x,i,j):edges(x,i,j) for x in sites for i,j in ((0,1),(0,2),(1,2))}
sel=[(x,0,1) for x in sites if (x[0]+x[1])%2==0]
k=len(sel); assert k==108
assert len(set.union(*(faces[x] for x in sel)))==4*k
assert all(len(faces[p]&faces[q])<4 for p in faces if p not in sel for q in sel)
def I(n):
 z=F(4)**n/factorial(n);S=z
 for j in range(1,65):
  z*=F(16,j*(j+n));S+=z
 q=F(16,65*(65+n))
 return S,S+z*q/(1-q)
assert I(2)[1]/I(1)[0]<F(82,100)
a=F(82,100)
assert 8*(sum(a**(4*t) for t in range(6))+a**5)<18
assert F(231,100)*13600<8*(4536-216)-162*18
assert sum(F(231,100)**j/factorial(j) for j in range(12))>10
assert 20**3888<10**5059
e=max(i for i in range(850) if M**k>10**i)
print(json.dumps(dict(B_lower=str(B), B_float=float(B), b=int(b), gain_decades=e, gauge_lower_power=20599-e, Zplus_lower_power=27785-e, disjoint_Jensen_certificate_upper_power=8541)))
