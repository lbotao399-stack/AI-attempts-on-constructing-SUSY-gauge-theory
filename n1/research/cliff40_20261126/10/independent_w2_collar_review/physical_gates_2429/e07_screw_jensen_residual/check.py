from fractions import Fraction as F
from math import factorial,ceil
import json
r=F(9,10); V=1296
K=64
def I(n):
 z=F(4)**n/factorial(n);S=z
 for j in range(1,K+1):
  z*=F(16,j*(n+j));S+=z
 q=F(16,(K+1)*(n+K+1))
 return S,S+z*q/(1-q)
a,b=I(1);c,d=I(2)
e=sum(F(8)**k/factorial(k) for k in range(K+1))
z=F(8)**K/factorial(K); q=F(8,K+1)
eh=e+z*q/(1-q)
l=F(335,10000)
assert a/(4*eh)>l
alpha=F(81,100)
assert c/b>alpha
mu=1-F(3,10)*r*r
credit=216*alpha**5*mu**2
gauge_power=ceil(8*(4536-credit)/F(23,10))
assert sum(F(23,10)**j/factorial(j) for j in range(41))+F(23,10)**41/factorial(41)/(1-F(23,420))<10
for i in range(4770,4790):
 if l**3240>F(1,10**i): chain_power=i;break
h=F(18,100)*r**3
assert h**216>F(1,10**192)
assert F(56699,2997000)>F(18,1000)
d=7776; g=F(18,1000); b=F(3999,1000); q=(b*b+4-g*g)/(64-g*g)
k=2410
assert d*q>k
for i in range(7100,7600):
 if g**(d-k)*8**k>F(1,10**i): pf_power=i;break
print(json.dumps(dict(status='PASS',wrap_credit_lower=str(credit),remaining_jensen_power=gauge_power,temporal_chain_power=chain_power,partition_gauge_lower_power=gauge_power+chain_power+192,positive_Pf_lower_power=gauge_power+chain_power+192+pf_power),indent=2))
