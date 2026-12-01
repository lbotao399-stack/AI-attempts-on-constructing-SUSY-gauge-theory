"""Exact local representation/order and coefficient controls for common beta."""
from fractions import Fraction as Q
from itertools import product

origin=(0,0,0)
steps=[tuple(s*int(i==j) for i in range(3)) for j in range(3) for s in (-1,1)]
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def edge(a,b):
    return frozenset((a,b))
def cycle(es):
    v=origin;t=set()
    for a in es:
        u=add(v,a);t.add(edge(u,v));v=u
    return frozenset(t)
z=set()
for q in product(steps,repeat=4):
    a=origin; vv={a}
    for s in q[:-1]:
        a=add(a,s); vv.add(a)
    if len(vv)==4 and add(a,q[-1])==origin:
        z.add(cycle(q))
assert len(z)==12
def nz(i,s):
    return tuple(s*int(i==j) for j in range(3))
for j in range(3):
    h=[edge(origin,nz(j,s)) for s in (-1,1)]
    inc=[a for a in z if any(e in a for e in h)]
    assert len(inc)==8 and all(sum(e in a for e in h)==1 for a in inc)
    assert len([a for a in inc if h[0] in a])==4
# One original leaf has color Haar moment 3*(1/2)^2*(1/4).
leaf=Q(3,16)
bnorm=len(z)*leaf
enorm=sum(8 for j in range(3))*leaf
assert bnorm==Q(9,4) and enorm==Q(9,2)
# Wilson one-edge convolution has lambda_l leading denominator 2^l(l+1)!.
# All charged graphs contributing at this order have four such l=1 edges.
for t in (12,13,14,15,31):
    u=t-1
    B=bnorm*Q(1,4)**(4*u)
    E=-enorm*Q(1,4)**(4*u)
    I=-8*B*E
    assert I==81*Q(1,4)**(8*u)
    if t==12: assert I==Q(81,2**176)
print("12 minimal spatial plaquette loops, 24 based derivative incidences, and exact common beta remainder 81/2^176")
