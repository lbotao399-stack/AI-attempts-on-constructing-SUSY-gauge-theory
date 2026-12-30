"""Exhaustive finite checks of translate thinning and the covering thresholds."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def masks(n, size):
    for entries in combinations(range(n),size):
        yield frozenset(entries)


def thin(v):
    count=0
    # Cyclic translates include periodic shapes and highly overlapping copies.
    weights=[(i*i+4*i+2)%7 for i in range(v)]
    for s in range(1,v+1):
        for shape in masks(v,s):
            regions=[{(i+x)%v for i in shape} for x in range(v)]
            costs=[sum(weights[i] for i in r) for r in regions]
            best={j:max(sum(weights[i] for i in set().union(*(regions[k] for k in subset)))
                        for subset in masks(v,j)) for j in range(1,v+1)}
            for t in range(1,v+1):
                n=(t+s-1)//s
                for chosen in masks(v,t):
                    unions=0
                    for i in range(v):
                        u=sum(i in regions[a] for a in chosen)
                        assert u<=s and (n-1)*u<=t
                        # t^n equally likely ordered draws.
                        hits=t**n-(t-u)**n
                        assert 2*hits*t>=n*u*t**n
                        unions+=weights[i]*hits
                    assert unions <= best[n]*t**n
                    assert n*sum(costs[i] for i in chosen)<=2*t*best[n]
                    count+=1
            for B in range(5):
                A=max([0]+[best[j]-j*B for j in best])
                assert sum(max(0,c-2*B) for c in costs)<=2*s*A
    return count


if __name__=='__main__':
    for t in range(1,65):
        for s in range(1,65):
            n=(t+s-1)//s
            for u in range(min(t,s)+1):
                prob=1-Q(t-u,t)**n
                p=Q(u,t)
                assert prob>=n*p-comb(n,2)*p**2>=n*p/2
    assert 11368 < 1152*Q(314159,100000)**2-1 < 1152*Q(314160,100000)**2-1 < 11369
    print("Translate subsets, incidence and excess",sum(thin(n) for n in range(2,8)))
