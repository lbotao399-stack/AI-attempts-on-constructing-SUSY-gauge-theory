#!/usr/bin/env python3
"""Literal flat AP Wilson symbol identity and heat scalar numerical sanity."""
from itertools import product
from collections import Counter
import math
import numpy as np

def exact_n2():
    # AP cos=0 in every axis; charged pi holonomy converts axis 0 to P.
    def squared(cs):
        a = [1-c for c in cs]
        return 1 + 2*sum(a[i]*a[j] for i in range(4) for j in range(i+1,4))
    ap = Counter(squared(c) for c in product([0,0], repeat=4))
    charged = Counter(squared(c) for c in product([1,-1],[0,0],[0,0],[0,0]))
    assert ap == {13:16}
    assert charged == {7:8,19:8}
    assert 7+19 == 2*13 and 7 != 19
    return ap, charged

def logweight(n, phi, u):
    p = (2*np.arange(n)+1)*math.pi/n
    cs = np.cos(p)
    def sector(shift):
        v = [1-np.cos(p+shift),1-cs,1-cs,1-cs]
        a = [v[i].reshape(tuple(n if j==i else 1 for j in range(4))) for i in range(4)]
        h2 = 1+2*sum(a[i]*a[j] for i in range(4) for j in range(i+1,4))
        assert h2.min() >= 1-1e-12 and h2.max() <= 49+1e-12
        w = u*np.sqrt(h2)/2
        return np.sum(w-math.log(2)+np.log1p(np.exp(-2*w)))
    return 2*sum(sector(s) for s in [0,phi/n,-phi/n])
def main():
    print("Exact counts:", exact_n2())
    for u in (1,2,10):
        observed = logweight(2,math.pi,u)-logweight(2,0,u)
        f=lambda r: u*math.sqrt(r)/2-math.log(2)+math.log1p(math.exp(-u*math.sqrt(r)))
        closed=32*(f(7)+f(19)-2*f(13))
        assert closed<0 and abs(observed-closed)<1e-10
    for n in (2,3,4,6,8,12,16,24):
        for u in (1,2,10):
            for phi in (0,math.pi/3,math.pi,2*math.pi):
                change=abs(logweight(n,phi,u)-logweight(n,0,u))
                rhs=9312*u*n**4*(96/97)**math.ceil(n/2)
                assert change<=rhs+1e-9
    print("PASS: exact counts, three sign checks, 96 numerical bound checks")
if __name__ == "__main__":
    main()
