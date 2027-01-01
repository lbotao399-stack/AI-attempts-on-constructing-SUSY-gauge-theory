"""Independent-of-Lean exact rational/algebra and support audits.
Not a numerical proof of infinite-dimensional CFC or physical mass gap.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial

# The common exponential factor cancels from the graph-recurrence check.
# For E≥0 and r=(1+E)^-1:
#   r (E^(n+1)+E^n)=E^n.
# For x=sE≥0, the finite exponential Taylor lower sum contains x^n/n!.
count=0
kills=set()
for E,s,n in product([Q(i,j) for i in range(0,28) for j in (1,2,5,19)],
                     [Q(i,j) for i in (1,2,3,7) for j in (1,4,13)],
                     range(12)):
    r = 1/(1+E)
    e0,e1=E**n,E**(n+1)
    assert r*(e0+e1)==e0
    x=s*E
    lower=sum(x**j/factorial(j) for j in range(n+3))
    assert e0/lower<=Q(factorial(n))/s**n
    count+=2
    if r*(e1-e0)!=e0: kills.add("wrong resolvent sign")
    if r*(e1+2*e0)!=e0: kills.add("wrong identity coefficient")
    if n>0 and e0/lower>1/(s**n): kills.add("missing factorial")
# r=0 actual zero extension: recurrence valid for all n≥0; at r=1,
# k=0 profile is one, higher powers vanish. The missing zero branch
# cannot be evaluated as an ordinary reciprocal formula.
for r in (Q(0),Q(1)):
    for n in range(12):
        f=lambda k: (0 if r==0 else 0**k)
        assert r*(f(n+1)+f(n))==f(n)
        count+=1
# Compact support geometry on exact rational finite configurations
# (finite audit of universal inequalities, not compactness itself).
supports=0
for axis,u,k in product(range(4), (Q(-7,3),Q(0),Q(11,2)),range(8)):
    coords=[tuple(u+Q(i+2,13)+Q(j,5) for j in range(4)) for i in range(k)]
    # Include repeated positions within the same word.
    points=coords+coords[:2]
    margin=min((x[axis]-u for x in points),default=Q(1))
    assert margin>0
    t=margin/2
    back=[tuple(x[j]-(t if j==axis else 0) for j in range(4)) for x in points]
    assert all(y[axis]>u for y in back)
    forward=[tuple(y[j]+(t if j==axis else 0) for j in range(4)) for y in back]
    assert forward==points
    supports+=1
    if points:
        bad=[tuple(x[j]+(t if j==axis else 0) for j in range(4)) for x in points]
        if bad != back: kills.add("backward shift reversed")
        if min(x[axis]-margin for x in points)==u: kills.add("margin equality allowed")
assert len(kills)==5, kills
print(f"PASS: {count} exact scalar checks, {supports} compact support configurations; 5 mutations killed")
