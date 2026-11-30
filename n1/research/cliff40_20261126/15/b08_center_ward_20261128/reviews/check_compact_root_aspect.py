"""Enclose the original compact Ward root coefficient at finite aspect ratio."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial

from mpmath import iv


iv.dps = 35
RADIUS = 24
HARMONIC = {"electric": Fraction(1,2), "full": Fraction(3,8), "magnetic": Fraction(1,4)}


def exact(value):
    return iv.mpf(value.numerator)/value.denominator


def coefficients():
    # Retain the whole cube. Its shells are grouped by the two integer
    # polynomials entering L_x; signs and spatial permutations contribute
    # their exact multiplicities.
    shells = defaultdict(lambda: [0,0])
    for axes in combinations_with_replacement(range(RADIUS+1),3):
        length = sum(x*x for x in axes)
        if length==0:
            continue
        permutations = factorial(3)
        for x in set(axes):
            permutations //= factorial(axes.count(x))
        copies = permutations*2**sum(x>0 for x in axes)
        shells[length][0] += copies
        shells[length][1] += copies*(length**2+sum(x**4 for x in axes))
    assert sum(m for m,_ in shells.values()) == (2*RADIUS+1)**3-1
    return [(2*iv.pi*iv.sqrt(n), m, (2*iv.pi)**4*total/8) for n,(m,total) in shells.items()]


def tail(coefficient, power):
    k = RADIUS+1
    assert Fraction(k+1,k)**power/20 < Fraction(1,2)
    assert sum(Fraction(3**j,factorial(j)) for j in range(10)) > 20
    return exact(Fraction(2*coefficient*k**power,20**k))


def evaluate(modes, lower, upper):
    rho = iv.mpf([exact(lower).a,exact(upper).b])
    weight = weighted = gradient = weighted_gradient = iv.mpf(0)
    for q,count,total in modes:
        a,b = iv.exp(-2*rho*q),iv.exp(-2*(1-rho)*q)
        denominator = 1-iv.exp(-2*q)
        w = q*(a+b)/(2*denominator)
        dw = -q**2*(a-b)/denominator
        weight += count*w
        weighted += total*w
        gradient += count*dw
        weighted_gradient += total*dw
    one = iv.mpf([0,1])
    weight += one*tail(624,3)
    weighted += one*tail(13*12**5,7)
    gradient -= one*tail(624*24,4)
    weighted_gradient -= one*tail(13*12**5*24,8)
    return rho,weight,weighted,gradient,weighted_gradient


def main():
    modes = coefficients()
    q,ws,ls,_,_ = evaluate(modes,Fraction(1,3),Fraction(1,3))
    for label,low,high in (("electric","672.45932","672.45934"),
                           ("full","768.94802","768.94804"),
                           ("magnetic","897.76500","897.76502")):
        value = ls/(ws+exact(HARMONIC[label]))
        assert exact(Fraction(low))<value<exact(Fraction(high)), (label,value)
        print(label, value)
    for n,sign in ((281,1),(282,-1)):
        q,ws,ls,_,_ = evaluate(modes,Fraction(n,1000),Fraction(n,1000))
        difference = 2*q**4*ls-21*(ws+exact(HARMONIC["full"]))
        assert sign*difference>0, difference
    # Differentiate the numerator of the difference. Subdivision keeps all
    # occurrences of rho in each enclosure within the same narrow cell.
    for j in range(2810,2820):
        q,_,ls,ds,dl = evaluate(modes,Fraction(j,10000),Fraction(j+1,10000))
        assert 8*q**3*ls+2*q**4*dl-21*ds < 0
    print("One simple full-probe aspect crossing between 281/1000 and 282/1000.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    main()
