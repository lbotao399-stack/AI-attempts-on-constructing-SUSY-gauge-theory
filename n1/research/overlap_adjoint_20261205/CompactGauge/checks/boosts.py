"""Integral spin lifts, Lorentz signs, the charge matrix and the slab edge sum."""
from itertools import product
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, ident, mul, scale, tr
from channels import gamma, sig, c
from shell_action import V


def upper(mat):
    return [r[:2] for r in mat[:2]]


def boost():
    s=tr([r[2:] for r in mul(c,gamma[3])[:2]])
    for j in range(3):
        assert scale(mul([r[2:] for r in V[j][:2]],s),1j)==sig[j]
        assert upper(mul(gamma[3],gamma[j]))==scale(sig[j],1j)
    I=ident(2)
    def dot(u):
        return add(*(scale(m,r) for m,r in zip(sig,u)))
    for n in product(range(-3,4),repeat=3):
        d2=sum(x*x for x in n)
        d=isqrt(d2)
        if not d or d*d!=d2:
            continue
        B=dot(n)
        assert mul(B,B)==scale(I,d2)
        for x,y in ((5,3),(13,5),(17,-8)):
            # d times a common positive multiple of exp(-beta sigma_b/2).
            L=add(scale(I,x*d),scale(B,-y))
            assert mul(L,add(scale(I,x*d),scale(B,y)))==scale(I,(x*x-y*y)*d2)
            for E,p in ((3,(1,2,2)),(6,(1,-2,1)),(1,(0,0,-1))):
                a=sum(k*l for k,l in zip(p,n))
                h=x*x+y*y
                z=2*x*y
                boosted=add(scale(I,h*d2*E-z*d*a),scale(dot(p),(x*x-y*y)*d2),
                            scale(B,2*y*y*a-z*d*E))
                assert mul(L,add(scale(I,E),dot(p)),L)==boosted


def matchings():
    # Pick a remaining leg, delete it or join it. All weights are exact rationals.
    from functools import cache
    for m in (1,2,3):
        @cache
        def bound(t):
            if not t:
                return 1
            i=t[0]
            return bound(t[1:])+sum(Q(1,(1+abs(j-i))**3)*bound(t[1:k]+t[k+1:])
                                     for k,j in enumerate(t[1:],1))
        for N in range(1,7):
            t=tuple(i for i in range(N) for _ in range(m))
            # 2 sum_{j>=1}(1+j)^(-3) <= 1 by integral comparison.
            assert bound(t)<=(1+2*m)**len(t)


if __name__=="__main__":
    boost()
    matchings()
    print("PASS boost signs on the chiral blocks, timelike and lightlike tests and exact slab matching recursion")
