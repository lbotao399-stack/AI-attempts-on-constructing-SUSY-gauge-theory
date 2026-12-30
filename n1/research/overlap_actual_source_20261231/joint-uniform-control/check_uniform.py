#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
s=Q(1,16)
n=0
# independent centers, all corners and middle of each coordinate
for centers in [(-300,11,401), (5,500,-800), (0,0,0)]:
    for offsets in product([Q(-8),Q(-2),Q(0),Q(2),Q(8)],repeat=3):
        x=[Q(v)+d for v,d in zip(centers,offsets)]
        flat=[s*(y-v) for y,v in zip(x,centers)]
        assert all(abs(z)<=Q(1,2) for z in flat); n+=1
        assert [z/s+v for z,v in zip(flat,centers)]==x; n+=1
        if max(map(abs,offsets))<=2:
            assert all(abs(z)<=Q(1,8)<Q(1,4) for z in flat); n+=1
        # actual separate position mode factorization, polynomial test proxy
        modes=[z*z+3*z+7 for z in flat]
        prodmode=Q(1)
        for z in modes: prodmode*=z
        p=Q(1)
        for y,v in zip(x,centers): p*=s*s*(y-v)**2+3*s*(y-v)+7
        assert prodmode==p; n+=1
# derivative scale: d^j f(s(x-v)), j=0,1,2 polynomial proxy
for v,x in product([-19,0,17],[-21,0,16]):
    u=s*(x-v)
    assert 2*s*s*(x-v)+3*s==s*(2*u+3); n+=1
    assert 2*s*s==s**2*2; n+=1
# mutations: common center, forgotten center, missing scale
assert abs(s*(401-(-300)))>Q(1,2)
assert abs(s*401)>Q(1,2)
assert s*(2*s*(Q(17)-Q(-19))+3) != 2*s*(Q(17)-Q(-19))+3
print(f"PASS: {n} exact finite geometry/scale checks and 3 detected mutations")
