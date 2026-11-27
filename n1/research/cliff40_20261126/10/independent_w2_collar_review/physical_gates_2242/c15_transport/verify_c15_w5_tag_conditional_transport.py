from fractions import Fraction as F
from itertools import product
from math import comb
q=F(16,17)
assert q*F(20,19)<1
assert ((1+q)/(1-q))**4==33**4
for r in range(1,8):
    shell=sum(sum(map(abs,x))==r for x in product(range(-r,r+1),repeat=4))
    assert shell==sum(comb(4,j)*2**j*comb(r-1,j-1) for j in range(1,min(r,4)+1))
# Generic mixture countercontrol: disjoint conditionally independent scores.
# Weight two fine states equally; given either U, the scores are deterministic.
rows=[(F(1,2),-1,-1),(F(1,2),1,1)]
assert sum(w*x*y for w,x,y in rows)-sum(w*x for w,x,y in rows)*sum(w*y for w,x,y in rows)==1
print("PASS shell count, exact reserve/majorant, and outer covariance obstruction")

