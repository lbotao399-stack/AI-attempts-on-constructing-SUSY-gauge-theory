from fractions import Fraction as F
from itertools import product,permutations
from collections import Counter
from math import prod,factorial
from functools import lru_cache
T=tuple(range(-21,22)); origin=[(x,F(1,43)) for x in T]
roll=[(x,F(a,81)) for x,a in Counter(map(sum,product((-1,0,1),repeat=4))).items()]
css=tuple(product((0,3),repeat=4)); cut=((0,0,0),(1,0,0))
orders=tuple(permutations(range(4)))
def f(t):return (t-2)//6
def prob(values,d,idx):return sum(p for x,p in values if (d+x)%6==idx)
@lru_cache(None)
def leg(c,target,cell,n):
 vals=roll if target else [(0,F(1))]
 counts=[(p,abs(f(c[0]+a)-f(c[0]+y))) for a in T for y,p in vals]
 tm=sum(p*(k if n else bool(k)) for p,k in counts)/43
 sp=sum(prod(prob(vals if k in o[:o.index(0)] else origin,c[k],cell[k-1])
             for k in (1,2,3)) for o in orders)
 return tm*sp/24
@lru_cache(None)
def frame(c,cell,n):
 return sum(leg(c,b,cell,n) for b in (0,1))
def edge(c,a,cell,n):
 d=tuple((x+3)%6 if j==a else x for j,x in enumerate(c))
 p=frame(c,cell,n)+frame(d,cell,n)
 if a==0:
  p+=sum(w for y,w in roll if f(c[0]+y)!=f(c[0]+y+3))*prod(prob(roll,c[k],cell[k-1]) for k in (1,2,3))
 return p
active=[(c,a) for c in css for a in range(4) if not (a==1 and c[2:]==(0,0))]
assert len(active)==60
Fsum,Nsum=[sum(edge(c,a,u,n) for c,a in active for u in cut) for n in (False,True)]
assert Fsum==F(390364436564,67292260083)
assert Nsum==F(7271853635686,605630340747)
s2=F(283,200) # upper sqrt(2)
assert s2*s2>2
assert 27-s2*Fsum>F(1879,100)
d=F(1,512*43**8)
assert 3**88*(8*d)**6 < F(1,10**30)
a0=F(2624,10000)
assert F(21,80)-F(1,10**30)>a0
assert (s2*Nsum/2)**2*F(3,40)/a0 < (27-F(224,10))**2
zlo=F(693147180559,10**12)
def hlo(m):return sum(zlo**(2*k)*m**k/factorial(2*k) for k in range(11))
assert hlo(F(1879,100))>10
assert hlo(F(224,10))>F(133,10)
M=F(25,24)/F(39,50)*94**4
p=F(133,10)*a0/M
pc=10*F(3,25)**3/9*160*F(32,87)**6/M
assert p>F(1,2**25) and pc>F(1,2**37)
print('PASS shared-tag exact incidence and multiplicity, native Wilson conditional Kbar floor, both weighted odds bounds')
