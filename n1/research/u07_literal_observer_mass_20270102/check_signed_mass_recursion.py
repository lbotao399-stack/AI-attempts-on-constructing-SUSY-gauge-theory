"""Exact finite algebra checks for the orbit, signed unit and radius exponents."""
from fractions import Fraction as Q
from itertools import product, permutations
from functools import reduce
from operator import mul
orbit=set(product((-1,1),repeat=4))
assert len(orbit)==16
pairs={frozenset((p,tuple(-x for x in p))) for p in orbit}
assert len(pairs)==8
for p in orbit:
    assert sum(x*x for x in p)==4
    for pi in permutations(range(4)):
        for signs in orbit:
            assert tuple(signs[i]*p[pi[i]] for i in range(4)) in orbit
# Exact fixed-ratio positive signed column eigenvalues with variable h test.
# This audits the unit algebra only, not the computed physical values.
Ls=[3,5,7,3]
h=[Q(3),Q(5),Q(2),Q(7),Q(4)]
lam=[Q(5,4),Q(3,4),Q(7,8),Q(9,8)]
M=[lam[i]*(h[i]/h[i+1])**2*Q(1,Ls[i]**3) for i in range(len(Ls))]
a0=Q(1,13)
a=a0/reduce(mul,Ls)
R=a**4*a0**-3*(h[0]/h[-1])**2/reduce(mul,M)
assert R==a/reduce(mul,lam)
assert Q(4)-3-Q(1,100)-Q(7,10)==Q(29,100)
assert Q(7,10)+Q(2,5)-1==Q(1,10)
assert 2*Q(1,25)-Q(1,100)==Q(7,100)
assert 4-4*Q(9,10)-Q(11,10)-Q(1,25)==-Q(37,50)
print("Exact 16-mode/8-pair AP orbit, variable-h unit telescoping and radius powers passed.")
