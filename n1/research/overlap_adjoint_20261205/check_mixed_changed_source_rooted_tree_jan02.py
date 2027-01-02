"""Exact finite confidence checks for the positive mixed-change receiver."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def connected(vertices, supports):
    seen = {vertices[0]}
    while True:
        more = {v for v in vertices if any(supports[v] & supports[u] for u in seen)}
        if more <= seen:
            return len(seen) == len(vertices)
        seen |= more


def multiply(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items():
            if i & j == 0:
                out[i | j] = out.get(i | j, F(0)) + x*y
    return out


def exact_connected(supports, activities, root, mask):
    others = [i for i in range(len(supports)) if i != root]
    total = F(0)
    for k in range(len(others)+1):
        for tail in combinations(others, k):
            ids = (root,) + tail
            if connected(ids, supports):
                prod = {0: F(1)}
                for i in ids:
                    prod = multiply(prod, activities[i])
                total += prod.get(mask, 0)
    return total


def hit(supports, activities, label):
    # e^n < 3^n; choosing cover n=|support|, V=1 is allowed.
    return max(sum((3**len(x))*activities[v].get(label,F(0))
                   for v,x in enumerate(supports) if s in x)
               for s in set.union(*supports))


def run():
    rng=Random(20270102)
    checked=0
    for case in range(120):
        n=7; supports=[]
        for _ in range(n):
            start=rng.randrange(5); width=rng.randrange(1,4)
            supports.append(set(range(start,start+width)))
        k=1+case%3; labels=1<<k
        activities=[{0:F(1,100000)}] # root unchanged
        for _ in range(n-1):
            acts={mask:F(rng.randrange(1,10),1000000) for mask in range(labels)
                  if mask==0 or (case%2==0 and mask.bit_count()==1) or case%2}
            activities.append(acts)
        B={mask:hit(supports,activities,mask) for mask in range(labels)}
        assert B[0]<=F(1,2)
        val=exact_connected(supports,activities,0,labels-1)
        # d=1, V=1, a=0. Use conservative e^n > 2^n in RHS.
        if case%2==0:
            r=[1/(2*k*B[1<<i]) for i in range(k)]
        else:
            r=[F(1)]*k
        def radius(mask):
            out=F(1)
            for i,ri in enumerate(r):
                if mask & (1<<i):out*=ri
            return out
        assert sum(B[m]*radius(m) for m in range(labels))<=1
        bound=2**len(supports[0])*activities[0][0]/radius(labels-1)
        assert val<=bound,(case,val,bound)
        checked+=1
    # Overlap: one primitive carries both changes; singleton prices are zero.
    supports=[{0},{0}]; activities=[{0:F(1,100)},{3:F(1,100)}]
    assert hit(supports,activities,1)==hit(supports,activities,2)==0
    assert exact_connected(supports,activities,0,3)==F(1,10000)>0
    print(f'PASS: {checked} exact rational connected-collection cases; mixed-owner negative control.')

if __name__=='__main__':run()
