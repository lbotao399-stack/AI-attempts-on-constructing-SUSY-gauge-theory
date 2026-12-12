from fractions import Fraction as Q
from itertools import product
from collections import defaultdict

p=Q(1,3)
def w(bit):
    return p if bit else 1-p
def statew(x):
    return w(x[0])*w(x[1])*w(x[2])
states=list(product((0,1),repeat=3))
noise=list(product((0,1),repeat=3))   # chosen e, fresh B, fresh S
def obs(x):
    return 3*x[0]-2*x[1]+x[2]
def g(y):
    return y-p
u2=sum(statew(x)*obs(x)**2 for x in states)
g4=sum(w(y)*g(y)**4 for y in (0,1))
for m in range(1,5):
    fail=Q(0); pair_delta=Q(0)
    m0=defaultdict(Q); m1=defaultdict(Q); mg=defaultdict(Q)
    for seq in product(noise,repeat=m):
        f=Q(1)
        for _,v,s in seq:
            f*=w(v)*w(s)/2
        for x in states:
            z0=list(x); z1=list(x)
            found=False
            mass=f*statew(x)
            for i,v,s in seq:
                bad0=(z0[1-i]==1)
                bad1=(z1[1-i]==1)
                found=found or bad0
                z0[i]=v
                if not bad1:
                    z1[i]=v
                z0[2]=z1[2]=s
            if not found:
                assert z0==z1
            fail+=mass*int(found)
            pair_delta+=mass*g(v)*(obs(z0)-obs(z1))
            m0[tuple(z0)]+=mass
            m1[tuple(z1)]+=mass
            mg[v]+=mass
    assert all(m0[x]==statew(x)==m1[x] for x in states)
    assert all(mg[y]==w(y) for y in (0,1))
    assert fail <= m*p
    assert pair_delta**4 <= 16*u2**2*g4*fail
assert (Q(9,16)-Q(1,10))/4==Q(37,320)
assert Q(37,320)-Q(1,10)==Q(1,64)
print("R168 short rare suffix: 4 exact stationary coupled horizons, gates, Holder and physical scales PASS")
