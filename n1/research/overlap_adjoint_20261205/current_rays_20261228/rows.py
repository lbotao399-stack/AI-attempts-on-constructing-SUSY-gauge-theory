"""First-order ray tests. Exact integer hinge functions, no floating point.

The row is tested against every column at the same total pair. Test directions
include every breakpoint of the absolute determinant sums being compared.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd


def base(u):
    k = gcd(*u)
    return u[0]//k, u[1]//k


def angle(u):
    return Fraction(u[0],sum(u))


def area(a,b):
    return abs(a[0]*b[1]-a[1]*b[0])


def hinge(c,l):
    return sum(area(a,l) for a in c)


def check(d):
    lower = [(i,j-i) for j in range(1,d) for i in range(j+1)]
    layer = [(i,d-i) for i in range(d+1)]
    directions = sorted(set(map(base,lower+layer)),key=angle)
    columns = rows = other = collisions = holes = 0
    for s in range(1,d+2):
        buckets = defaultdict(list)
        for top in combinations(layer,s):
            buckets[sum(a for a,b in top)].append((top,tuple(hinge(top,l) for l in directions)))
        assert all(len({u for _,u in b})==len(b) for b in buckets.values())
        for b in buckets.values():
            for top,H in b:
                columns+=1
                c = Counter(map(base,lower+list(top)))
                assert all(k*sum(u)<=d and (k+1)*sum(u)>=d for u,k in c.items())
                rays = sorted(c,key=angle)
                high = sorted((p for p in c.values() if p>1),reverse=True)
                n = len(rays)-len(high)
                if len(high)>=3:
                    p,q = high[0],high[2]
                    assert 2<=q<=d//2 and n>=d-2 and n>=q and q+n>=p
                for p,q in zip(rays,rays[1:]):
                    assert area(p,q)==1 and sum(p)+sum(q)>=d
                    if c[p]>1 and c[q]>1:
                        assert d==2 and n==0
                        continue
                    if c[q]>1:
                        p,q = q,p
                    u = (c[p]*p[0],c[p]*p[1])
                    v = (u[0]+q[0],u[1]+q[1])
                    assert v==base(v) and v not in c
                    rows+=1
                    if sum(p)+sum(q)==d:
                        holes+=1
                    if len(b)==1:
                        continue
                    # Drop the identical filled layers on both sides.
                    delta = [area(u,l)+area(q,l)-area(v,l) for l in directions]
                    target = tuple(h-z for h,z in zip(H,delta))
                    extra = hinge(top,v)-area(u,v)-area(q,v)
                    for alt,F in b:
                        if top==alt:
                            continue
                        other+=1
                        if any(x<y for x,y in zip(F,target)) or hinge(alt,v)<extra:
                            continue
                        collisions+=1
                        assert all(x>=h for x,h in zip(F,H))
                        assert any(x>h for x,h in zip(F,H))
    assert columns==2**(d+1)-1
    return columns,rows,other,collisions,holes


if __name__=='__main__':
    assert __debug__
    total=(0,)*5
    print('d columns tested_rows alternatives remaining missing_mediants')
    for d in range(1,11):
        data=check(d)
        total=tuple(x+y for x,y in zip(total,data))
        print(d,*data)
    assert total[3]>0 and total[4]>0
    print('all',*total)
    print('PASS')
