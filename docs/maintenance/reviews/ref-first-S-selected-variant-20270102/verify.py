from fractions import Fraction as Q
from itertools import product
from math import prod, exp
n=0
for length in range(6):
    for chi in product([Q(0),Q(1,4),Q(1,2),Q(1)], repeat=length):
        weights=[(1-c)*prod(chi[:i]) for i,c in enumerate(chi)]
        assert sum(weights)==1-prod(chi)
        h=Q(7,13) if 0 in chi else Q(0)
        assert sum(h*w for w in weights)==h
        assert h*prod(chi)==0
        n+=1
# Repetition is one event but each selected label keeps its factor.
e=("e","f","e","g","f")
for chis in product([Q(0),Q(1,3),Q(1)],repeat=3):
    c=dict(zip(("e","f","g"),chis))
    weights=[(1-c[x])*prod(c[y] for y in e[:i]) for i,x in enumerate(e)]
    assert sum(weights)==1-prod(c[x] for x in e)
    for chosen in product(range(len(e)),repeat=3):
        reps={e[i] for i in chosen}
        slots={(x,k) for x in reps for k in range(3)}
        assert len(slots)==3*len(reps)
        if prod(weights[i] for i in chosen):
            assert all(c[e[i]] != 1 for i in chosen)
        assert len(chosen)==3
        n+=1
# Actual squared radius quiet support converts to original physical t.
for y in (4,16,64):
    g=Q(1,int(y**.5)); S=Q(12); delta=Q(1,5); R=delta*S/2; t=g*S
    for v in product(range(-5,6),repeat=3):
        r2=sum(Q(x*x,16) for x in v)
        if r2<4*R*R: assert g*g*r2<(delta*t)**2
        if r2<=R*R:assert r2/R**2<=1
        n+=1
# One protected outer exponent is not the raw outside multiplier.
assert abs(exp(.5*.7)-1-.5*(exp(.7)-1))>1e-3
print("PASS",n,"exact rational ordered/physical rare checks")
