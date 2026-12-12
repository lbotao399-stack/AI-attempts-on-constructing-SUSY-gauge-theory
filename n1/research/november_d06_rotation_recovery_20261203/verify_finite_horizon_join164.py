#!/usr/bin/env python3
"""R164 exact nonstationary co-adapted finite-path fixtures, not an SYM simulation."""

from fractions import Fraction as Q
from itertools import product

S = tuple(product((-1, 1), repeat=2))
nchecks = 0
for initial_r in [Q(k, 8) for k in range(-8, 9)]:
    initial = {s: (1 + initial_r*s[0]*s[1])/4 for s in S}
    for alternate in (False, True):
        prev = dict(initial)
        path = {(s,s):initial[s] for s in S}
        cross_total = Q(0)
        generator_total = Q(0)
        for k in range(12):
            same = not alternate or k % 2 == 0
            K = {}
            for s,z in product(S, repeat=2):
                c = Q(1,8) if (s[0]*s[1]==1) == same else Q(0)
                w,y = s[0]!=z[0],s[1]!=z[1]
                K[s,z] = {(True,True):c, (True,False):Q(1,8)-c,
                          (False,True):Q(1,4)-c,(False,False):Q(5,8)+c}[w,y]
            for s in S:
                assert sum(K[s,z] for z in S)==1
                assert sum(K[s,z] for z in S if s[0]!=z[0])==Q(1,8)
                assert sum(K[s,z] for z in S if s[1]!=z[1])==Q(1,4)
            cur = {z:sum(prev[s]*K[s,z] for s in S) for z in S}
            for i in (0,1):
                assert sum(cur[z] for z in S if z[i]==1)==Q(1,2)
            initial_pairing=sum(s[0]*s[1]*initial[s] for s in S)
            old_pairing=sum(s[0]*s[1]*prev[s] for s in S)
            new_pairing=sum(z[0]*z[1]*cur[z] for z in S)
            cross = sum(prev[s]*K[s,z]*(z[0]-s[0])*(z[1]-s[1])
                        for s,z in product(S,repeat=2))
            operator=Q(3,4)*old_pairing
            assert cross==operator+new_pairing-old_pairing
            cross_total += cross
            generator_total += operator
            assert cross_total==generator_total+new_pairing-initial_pairing
            path = {(s,z):sum(path.get((s,w),0)*K[w,z] for w in S)
                    for s,z in product(S,repeat=2)}
            m=k+1
            assert sum(s[0]*z[1]*path[s,z] for s,z in path)==Q(1,2)**m*initial_pairing
            movement=sum((z[0]-s[0])**2*path[s,z] for s,z in path)
            assert movement==2*(1-Q(3,4)**m) <= 2*m*Q(1,4)
            prev=cur
            nchecks += 1
assert Q(8,9)/4==(Q(4,3)-Q(8,9))/2==Q(2,9)
assert 2*Q(2,9)-Q(2,5)==Q(2,45)
print(f"R164: {nchecks} exact horizons, co-adapted endpoint/movement and Cesàro boundary identities, physical exponents PASS")
