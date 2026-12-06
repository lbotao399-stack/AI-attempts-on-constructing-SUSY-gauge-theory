from fractions import Fraction as Q
from itertools import product
from math import isqrt
S = set()
for i in range(4):
    for s in [-1,1]:
        S.add(tuple(2*s if j==i else 0 for j in range(4)))
S.update(product([-1,1],repeat=4))
assert len(S)==24
checks=0
for m in range(1,5):
    L=2**m
    n=L**2
    pts=set()
    for x,y,z in product(range(-L,L+1),repeat=3):
        d=n-x*x-y*y-z*z
        if d>=0:
            w=isqrt(d)
            if w*w==d:
                pts.add((x,y,z,w)); pts.add((x,y,z,-w))
    assert pts=={tuple(v*(L//2) for v in p) for p in S}; checks+=1
    for degree,expected in [(2,(6,6)),(4,(3,3)),(6,(Q(9,4),Q(3,2)))]:
        actual=(sum(Q(p[0],L)**degree for p in pts),
                sum(Q(p[0]+p[1],L)**degree/Q(2)**(degree//2) for p in pts))
        assert actual==expected; checks+=1
for a in [Q(1,2),Q(1,300),Q(3,8)]:
    for T in [1,2,17,91]:
        for M in [1,Q(7,5),Q(80,9)]:
            assert (a*T)**4*M/a**2==a**2*T**4*M; checks+=1
for c in [Q(j,20) for j in range(-20,21)]:
    assert 2*c*c-1+3-4*c==2*(1-c)**2; checks+=1
print(f"{checks} exact shell enumeration/moment, window price, and cosine identity checks passed")
