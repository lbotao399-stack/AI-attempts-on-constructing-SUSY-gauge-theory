from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import isqrt,factorial,ceil
import json
eta=F(353,1620000);V=6**4;cotree=3889
p=F(3141592653,10**9)
def atan(s,n):return sum((-1)**i*s**(2*i+1)/(2*i+1) for i in range(n))
assert 16*atan(F(1,5),12)-4*atan(F(1,239),13)>p
cs=[1,F(1,2),-F(1,2),-1,-F(1,2),F(1,2)]
W=2**20
def cu(j):
 x=p*abs((j+18)%36-18)/18
 return min(F(1),sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(13)))
floors=Counter()
for t,x,y,z in product(range(6),repeat=4):
 A=4-cs[x]-cs[y]-cs[z]
 value=A*A-2*A*cu(6*t+3-x)+1+sum(1-cs[k]**2 for k in (x,y,z))
 value*=W*W; floors[F(isqrt(value.numerator//value.denominator),W)]+=1
assert sum(floors.values())==V and min(floors)>F(1,2)
def terms(r):
 y=7*r/(1-r*r/4)
 c=sum((-1)**i*y**(2*i)/factorial(2*i) for i in range(4))
 assert y<F(3,2)
 if c<=0:return
 gamma=2*c*c/37-eta
 if gamma<=0:return
 h=F(21,100)*r**3
 assert 4-r*r>F(198,100)**2
 cost=ceil(8*6*cotree*F(3,10)*r*r/F(23,10))
 return gamma,h,cost
r=F(19,100)
g,h,c=terms(r)
z=h**cotree
for s,n in floors.items():z*=max(g,s-8*r-eta)**(6*n)
x=F(23,10)
assert sum(x**j/factorial(j) for j in range(41))+x**41/factorial(41)/(1-x/42)<10
e=9254
assert z>F(1,10**(e-c))
assert (F(213,1000)*F(225,1000)**3)**cotree*20**3888<F(1,10**5000)
print(json.dumps(dict(r=str(r), gamma_floor=str(g),Zplus_strict_lower='1e-9254',old_Zminus_upper='1e-780',gap_decades=8474,jensen_exponent=c),indent=2))
