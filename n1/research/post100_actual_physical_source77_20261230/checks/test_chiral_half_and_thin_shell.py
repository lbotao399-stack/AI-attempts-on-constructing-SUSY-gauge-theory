"""Finite algebra/geometry checks of the fixed-chirality covariance receiver.
These do not test the interacting stationary law or full chronological covariance.
"""
from itertools import combinations,product
from fractions import Fraction as F
import random, numpy as np

pairs=list(combinations(range(4),2))
star=np.zeros((6,6),dtype=int)
for i,(a,b) in enumerate(pairs):
    c,d=[j for j in range(4) if j not in (a,b)]
    seq=(a,b,c,d)
    sign=(-1)**sum(seq[k]>seq[l] for k in range(4) for l in range(k+1,4))
    star[pairs.index((c,d)),i]=sign
assert np.array_equal(star@star,np.eye(6,dtype=int))

# For real q the exact image covariance is d d^T / norm(q)^2,
# where d is wedge q on one-forms. Prove the half and cross norm algebra
# by integer comparisons, no floating tolerance for the identities.
rng=random.Random(12077)
I=np.eye(6,dtype=np.int64)
for _ in range(1000):
    q=np.array([rng.randrange(-19,20) for _ in range(4)],dtype=np.int64)
    if not q.any():q[0]=1
    d=np.zeros((6,4),dtype=np.int64)
    for k,(a,b) in enumerate(pairs):
        d[k,b]=q[a];d[k,a]=-q[b]
    R=d@d.T;n=int(q@q)
    assert np.array_equal(R@R,n*R)
    assert np.array_equal(R+star@R@star,n*I)
    for sign in (-1,1):
        twice=I+sign*star
        assert np.array_equal(twice@R@twice,n*twice)
    C=(I+star)@R@(I-star)
    # Cross operator on opposite chirality has norm 1/2, generically.
    assert np.array_equal(C@C.T,2*n*n*(I+star))

# Arbitrary union of cubes, thin shell in 2/3/4 d. Direct count and
# coordinate-line expansion identity. Finite checks of geometry only.
def ball(a,r):
    return set(product(*(range(x-r,x+r+1) for x in a)))
for dim,trials in [(2,50),(3,30),(4,15)]:
    for _ in range(trials):
        R=rng.randrange(2,5);w=rng.randrange(1,R//2+1);A=[tuple(rng.randrange(-4,5) for _ in range(dim)) for _ in range(rng.randrange(1,5))]
        outer=set().union(*(ball(a,R) for a in A)); inner=set().union(*(ball(a,R-w) for a in A))
        prev=inner; pieces=[]
        for axis in range(dim):
            radii=[R if i<=axis else R-w for i in range(dim)]
            cur=set().union(*(set(product(*(range(x-r,x+r+1) for x,r in zip(a,radii)))) for a in A))
            pieces.append(cur-prev);prev=cur
        assert prev==outer
        assert set.union(*pieces)==outer-inner
        assert sum(map(len,pieces))==len(outer-inner)
print("PASS 1,000 integer Hodge/exact image identities and 95 finite coordinate shell expansions.")
print("No claim of mixed-mask half covariance, curved physical response or U1 closure.")
