"""Exact scalar estimate checks, not a simulation or C15 law certificate."""
from fractions import Fraction as F
count=0
for j in range(1,64):
    r=F(j,64)
    mu=r*r
    for k in range(0,8):
        e=k*mu/504
        if 18*e>mu/4: continue
        for tick in range(0,11):
            d=r*tick/22
            assert d<r/2
            assert d*d<mu*(1-d)-18*e
            count+=1
assert count>1000
print(count, 'exact scalar controls exclude a Wilson singular modulus below sqrt(mu)/2')
print('scope: scalar implication only, not coarse C positivity, thermal law or Pf orientation')
