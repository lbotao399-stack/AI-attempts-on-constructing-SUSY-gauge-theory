"""Exact finite reductions; not a numerical test of the physical Haar law."""
from fractions import Fraction as F
from itertools import product

def tv(p,q):
    return sum(abs(a-b) for a,b in zip(p,q))/2

# Explicit 14-coordinate independent-block test. Traversing all seven
# flips separately in either group changes the target probability from
# 1-eps to eps; worst-case single-coordinate influence along either path
# must add to >=1-2eps, and the disjoint groups both contribute.
triangle_cases=0
for den in (3,5,10,50,100):
    eps=F(1,den)
    for shift in range(8):
        probs=[F(1)-eps+(2*eps-1)*F(k,7) for k in range(8)]
        # Two different staircase paths with same endpoints; nonmonotone
        # interior deviations also allowed within [0,1].
        q=[(x,1-x) for x in probs]
        r=[q[0]]+q[1:7][shift%6:]+q[1:7][:shift%6]+[q[-1]]
        lo=tv(q[0],q[-1]);
        assert sum(tv(q[i],q[i+1]) for i in range(7))>=lo
        assert sum(tv(r[i],r[i+1]) for i in range(7))>=lo
        assert sum(tv(q[i],q[i+1])+tv(r[i],r[i+1]) for i in range(7))>=2*lo
        triangle_cases+=1

# TV secant + optimal ratio bound: choose rational sqrt R = s so b/a≤s².
# (s−1)/(s+1) equals tanh((log R)/4).
secant_cases=0
for s in map(F,(1,2,3,4,5,10)):
    R=s*s
    for ai,bi in product(range(1,26),range(25,101)):
        a,b=F(ai,25),F(bi,25)
        if b/a>R or b==a: continue
        c=(1-a)*(b-1)/(b-a)
        assert c <= (s-1)/(s+1)
        # For any grid r∈[a,b], positive-part ≤ secant through endpoints.
        for k in range(8):
            r=a+(b-a)*F(k,7)
            assert max(F(0),r-1) <= (b-1)*(r-a)/(b-a)
            secant_cases+=1
print(f'PASS exact finite triangle {triangle_cases}, TV secant/ratio {secant_cases}')
