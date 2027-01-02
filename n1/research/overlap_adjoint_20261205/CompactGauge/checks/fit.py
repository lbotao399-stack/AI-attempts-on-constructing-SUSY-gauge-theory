"""Exact arithmetic checks at variable smoothing and slot-weight joints."""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import Counter


def convolve(a,b):
    result = Counter()
    for x,c in a.items():
        for y,d in b.items():
            result[x+y] += c*d
    return result


def box(width, scale):
    r = width//2
    return {k*scale:1 for k in range(-r,r+1)}


def filters():
    for ratios in ((3,9,3),(3,3,9),(9,3,3)):
        for increments in product(range(2), repeat=2):
            orders = (5,5+increments[0],5+sum(increments))
            actual = {0:1}
            for j,l in enumerate(ratios):
                for _ in range(orders[j]):
                    actual = convolve(actual,box(l,prod(ratios[j+1:])))
            factored = {0:1}
            for _ in range(orders[0]):
                factored = convolve(factored,box(prod(ratios),1))
            for j in (1,2):
                if orders[j]!=orders[j-1]:
                    factored = convolve(factored,box(prod(ratios[j:]),1))
            assert actual == factored
            assert sum(actual.values()) == prod(r**j for r,j in zip(ratios,orders))
            if any(increments):
                assert sum(actual.values()) != prod(ratios)**5


def tangent():
    ratios = [3**5,3**5,3**6,3**7,3**7]
    weights = [2,4,4,6,9,18]
    for m in (4,6,8,12,18,24,36,60):
        for signs in product((-1,1),repeat=len(ratios)):
            c = [F(1)]
            evol = []
            for j,(s,l) in enumerate(zip(signs,ratios)):
                theta = F(weights[j],weights[j+1])**2
                diag = F(1)+F(s,8)
                off = F(s,8) if m==4 else F(0)
                assert diag-abs(off)>0
                assert F(3,4) <= diag+off <= F(5,4)
                u = theta*(diag+off)/l**3
                evol.append(u)
                c.append(c[-1]/u)
            width = prod(ratios)
            bare = F(weights[0],weights[-1])**2*c[-1]/width**4
            assert F(4,5)**len(ratios) <= width*bare <= F(4,3)**len(ratios)
            initial = bare*weights[-1]**2
            for j in range(len(ratios),-1,-1):
                assert initial == weights[0]**2*c[j]/prod(ratios[:j])**4
                if j:
                    initial *= ratios[j-1]**4 * evol[j-1]
            assert initial/weights[0]**2 == 1
    # A universal odd mass expansion is invalid for the order-six symmetry.
    assert (2+2)%6 == (-2)%6 and (2+2+2)%6 == 0 and 2%6 != (-2)%6


def powers():
    # Exponents appearing before taking the schedule constants.
    assert F(11,24)-F(1,12)==F(3,8)
    assert F(16,24)-F(16,8)+F(8,4)==F(2,3)
    assert 4*(F(1,4)-F(4,24)-1)==-F(11,3)
    assert F(3,8)/F(11,24)==F(9,11)
    for r in (-1,0,1):
        assert r-F(3+2*r,2)==-F(3,2)
    assert 4-3-F(2,100)-F(7,10)==F(28,100)
    assert 4-3-2*F(7,10)==-F(4,10)
    assert F(1,100)-2*F(1,25)==-F(7,100)
    assert F(1,400)/(1-F(1,400))==F(1,399)
    assert F(1,144)-F(1,1000)>0


if __name__ == "__main__":
    filters()
    tangent()
    powers()
    print("PASS 12 filter histories, 256 weighted tangents, cumulant and response powers")
