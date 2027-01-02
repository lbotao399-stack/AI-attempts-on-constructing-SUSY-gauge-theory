"""Independent exact finite scalar/owner registration model.
Not a simulation of the actual fitted history or native verification.
Integer powers encode the original fractional cutoff roots exactly.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import defaultdict
rng=Random(20270102)
# Finite periodic one-dimensional sub-roster, many signed permutations;
# each physical face stays separate within one representative position.
n=37
channels=8
B=2
def dist(x,y): return min((x-y)%n,(y-x)%n)
def halo(D,r): return {x for x in range(n) if any(dist(x,y)<=r for y in D)}
def parts(D):
    D=set(D); out=[]
    while D:
        a=D.pop(); C={a}
        while True:
            E = D & halo(C,8*B)
            if not E: break
            D-=E; C|=E
        out.append(C)
    return out
for attempt in range(256):
    s=[rng.randint(0,8) for _ in range(n)]
    t2=4
    F={x for x,sx in enumerate(s) if sx>t2}
    DS=parts(F)
    weights=[Q(1) if a<=t2 else Q(rng.randint(0,3),4) for a in s]
    # cutoff physical factor root^channels. On pass root may vary;
    # choose E=log physical root^channels + κs, encoded symbolically.
    # We track multiplicative cutoff roots separately from rational exponent.
    # For failed mask E=0. For pass mask h_i=1 by exact cancellation.
    # For pass root can be <1; randomize independently.
    for x in range(n):
        if s[x]<=t2: weights[x]=Q(rng.randint(1,4),4)
    kappa=Q(3,7)
    product_full=Q(1); exponent_full=Q(0)
    product_owners=[Q(1) for _ in DS]; exponent_owners=[Q(0) for _ in DS]
    reserved=[Q(0) for _ in DS]
    for channel in range(channels):
        for actual in range(n):
            # channel bijection, native anchor within B of physical face
            p=(actual+channel*7)%n
            anchor=(p+((channel%3)-1))%n
            healthy=p not in F
            root=Q(1) if healthy else weights[p]
            exponent=Q(0) if healthy else kappa*s[p]/channels
            owed=Q(0) if healthy else Q((s[p]-t2)**2,channels)
            product_full*=root; exponent_full+=exponent
            owners=[j for j,D in enumerate(DS) if anchor in halo(D,B)]
            assert len(owners)<=1
            if not healthy: assert len(owners)==1
            if owners:
                j=owners[0]
                product_owners[j]*=root; exponent_owners[j]+=exponent
                reserved[j]+=owed
    physical=Q(1); xponent=Q(0); e=Q(0)
    for p in F:
        physical*=weights[p]**channels
        xponent+=kappa*s[p]
        e+=(s[p]-t2)**2
    assert product_full==physical
    assert exponent_full==xponent
    z=Q(1)
    for h in product_owners:z*=h
    assert z==physical and sum(exponent_owners)==xponent and sum(reserved)==e
    for j,D in enumerate(DS): assert reserved[j]>=len(D)
print("PASS 256 exact signed finite registration models; zeros and nontrivial cut products, owner prices and disjoint sums")
