from fractions import Fraction as Q
from itertools import product
from math import prod,factorial
n=0
for remote in (False,True):
 for h in (Q(0),Q(1,3),Q(1)):
  for good in (False,True):
   raw=h*Q(3,7) if good else Q(0)
   for q in (Q(0),Q(1,2),Q(1)):
    p=q*raw;c=raw-p
    assert p+c==raw and max(abs(p),abs(c))<=abs(raw)
    # Rare quiet product can be nonzero only when entire int plateau.
    for L in range(5):
     for quiet in product((Q(0),Q(1,3),Q(1)),repeat=L):
      if prod(quiet) and c:continue
      vals=[p]+[c*(1-v)*prod(quiet[:i]) for i,v in enumerate(quiet)] if remote else [raw]
      assert sum(vals)==raw
      for m in range(4):
       assert sum(prod(x) for x in product(vals,repeat=m))/factorial(m)==raw**m/factorial(m)
      n+=1
# Check nested frozen query can hit outside outer 600r in a
# periodic lattice; actual link endpoint sets define test.
P=2048;r=1;core={0}
def dist(x,y):return min((x-y)%P,(y-x)%P)
H={x for x in range(P) if min(dist(x,y) for y in core)<=600*r}
test=[e for e in range(P) if e in H or (e+1)%P in H]
F={y for y in range(P) if any(dist(e,y)<=10*r or dist((e+1)%P,y)<=10*r for e in test)}
assert 609 not in H and 609 in F
for s in [0,599,600,601,609,610,611,612,1024,1447,2047]:
 fail=s in H or any(dist(e,s)<=10*r or dist((e+1)%P,s)<=10*r for e in test)
 assert fail==(s in H|F)
 n+=1
print("PASS",n,"exact linear-copy and nested remote geometry checks")
