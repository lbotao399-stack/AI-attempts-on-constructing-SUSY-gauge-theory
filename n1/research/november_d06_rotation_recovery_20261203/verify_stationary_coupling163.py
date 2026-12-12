#!/usr/bin/env python3
"""Exact finite R163 stationary one-step comparison and unequal-rate witness."""
from fractions import Fraction as Q
from itertools import product

states = list(product((-1, 1), repeat=2))
pi = {a: Q(1 + Q(a[0]*a[1], 2), 4) for a in states}
P = {}
for a in states:
    c = Q(1, 4) if a[0]*a[1] == 1 else Q(0)
    f = {(True, True): c, (True, False): Q(1, 4)-c,
         (False, True): Q(1, 2)-c, (False, False): Q(1, 4)+c}
    for z in states:
        P[a,z]=f[a[0]!=z[0],a[1]!=z[1]]
assert sum(pi.values())==1
assert all(P[a,z]>=0 for a,z in P)
assert all(sum(P[a,z] for z in states)==1 for a in states)
assert all(sum(pi[a]*P[a,z] for a in states)==pi[z] for z in states)
assert any(pi[a]*P[a,z]!=pi[z]*P[z,a] for a,z in P)
for a in states:
    assert sum(P[a,z] for z in states if a[0]!=z[0])==Q(1,4)
    assert sum(P[a,z] for z in states if a[1]!=z[1])==Q(1,2)
for i in (0,1):
    assert sum(pi[a] for a in states if a[i]==1)==Q(1,2)
assert sum(pi[a]*a[0]*a[1] for a in states)==Q(1,2)
D2 = sum(pi[a]*P[a,z]*(z[0]-a[0])*(z[1]-a[1]) for a,z in P)
W2 = sum(pi[a]*P[a,z]*(z[0]-a[0])**2 for a,z in P)
G2 = sum(pi[a]*P[a,z]*(z[1]-a[1])**2 for a,z in P)
assert (D2,W2,G2)==(Q(3,4),Q(1),Q(2))
assert D2==(Q(1,2)+Q(1))*Q(1,2) and D2**2 <= W2*G2
assert Q(1,2)*Q(1,2)!=Q(1)*Q(1,2)
for u,v in product(product((-1,0,1),repeat=2),repeat=2):
    du=lambda a,z: u[int(z[0]>0)]-u[int(a[0]>0)]
    dv=lambda a,z: v[int(z[1]>0)]-v[int(a[1]>0)]
    actual=sum(pi[a]*P[a,z]*du(a,z)*dv(a,z) for a,z in P)
    expected=(Q(1,2)+1)*(u[1]-u[0])*(v[1]-v[0])/8
    assert actual==expected
    assert actual**2<=sum(pi[a]*P[a,z]*du(a,z)**2 for a,z in P)*sum(pi[a]*P[a,z]*dv(a,z)**2 for a,z in P)
assert -Q(2,5)+Q(4,3)/2==Q(4,15)
assert -Q(2,5)+2==Q(8,5)
assert -Q(2,5)+Q(4,3)==Q(14,15)
print("R163: exact stationary nonreversible 4-state coupling, 81 increment pair checks, physical exponents PASS")
