"""Finite nested-grid and extensive log-cost controls. No path integral simulated."""
from fractions import Fraction as Q
from itertools import product
from math import prod

nref = nsel = ncost = 0
for L in range(2, 28):
    N = 4*L
    for o in range(2):
        for a in range(o,N,2):
            cell = {a,(a+1)%N}
            for b in range(N):
                reflected = {(2*b-1-x)%N for x in cell}
                assert any(reflected=={p,(p+1)%N} for p in reflected if p%2==o)
                nref += 1
    # Independent offsets in 4D factorize exactly; count each coordinate separately.
    for first,second in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        hits = []
        for coord in range(4):
            nc = 0
            active = coord in (first,second)
            for s in (0,1):
                anchor = (N-((-s)%2))%N
                small = {anchor,(anchor+1)%N}
                if not ({0,1} if active else {0}) <= small:
                    continue
                for t in range(L):
                    if len({((x-t)%N)//L for x in small})==1:
                        nc += 1
            hits.append(Q(nc,2*L))
        assert prod(hits) == Q(1,4)*Q(L-1,L)**4 >= Q(1,64)
        nsel += 1
for c,C,V,z in product([Q(1,11),Q(1),Q(13)], [Q(0),Q(2),Q(49)], range(1,16), range(0,155,7)):
    t=c/(2*(C+c))
    assert min(-c*V,C*V-z)<=-c*V/2-t*z
    ncost += 1
print(f"PASS {nref} periodic cell reflections / {nsel} four-dimensional offset-selection cases / {ncost} mixed-cost budgets")
