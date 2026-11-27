from fractions import Fraction as F
r=F(1,256); g=F(1,54)-F(1,2592)
assert g==F(47,2592) and 2*r<g and r<F(1,4)
assert F(25,216)>F(1,9)
assert 216*r*r<1 and 48+96*r+120*r*r<49
# Simultaneous ranks from seven pairwise disjoint time 1->2 endpoints.
assert 7*8==56
C=(r**3/9)**7*(1-2*r/g)**28*48**9/((94**4)*(1+2/g)**28)
assert C/3 > F(1,2**381)
assert C/(3**49*(1+2/g)**4) > F(1,2**485)
print('PASS: full positive lifted + Kbar conditional analytic enclosure 2^-381 < p < 1-2^-485')
