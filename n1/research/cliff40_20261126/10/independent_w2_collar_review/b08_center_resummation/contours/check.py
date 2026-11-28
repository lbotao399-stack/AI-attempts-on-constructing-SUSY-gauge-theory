from fractions import Fraction as F
N=36
assert F(27,10)**8 > 2000 # e > 2.7 from its elementary series
r=F(1,2000)
q=80*r
one=q**6/(80*(1-q))
wind=6*N**4*q**(N*N)/(80*(1-q))
two=4*one/(1-wind)
assert wind < F(1,10**1800)
assert two < F(2134,10**13)
print('one-plaquette bound',float(one/(1-wind)))
print('two-leaf mean deviation bound',float(two))
print('nontrivial-sector error < 10^-1800')
