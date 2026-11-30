"""Exact two-arc and signed-row algebra for logarithmic transition tails."""
from fractions import Fraction
from itertools import product

import sympy as sp


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to check each identity.")
    a, b, c = sp.symbols("a b c", real=True)
    g = a+2*c+b
    assert sp.expand((a+c)-(a+c+b/4-b/4)) == 0
    assert sp.expand((a+c-g)**2-(b+c)**2) == 0
    assert sp.expand(g*b-(b+c)**2-(a*b-c**2)) == 0

    # For two arcs, 2 cosh(x+y)-exp(y)cosh(x) is nonnegative at x,y >= 0.
    for exp_x, exp_y in product(map(Fraction,(1,2,3,7)), repeat=2):
        cosh_x = (exp_x+1/exp_x)/2
        cosh_xy = (exp_x*exp_y+1/(exp_x*exp_y))/2
        assert exp_y*cosh_x <= 2*cosh_xy
    X,Y = sp.symbols("X Y", real=True, positive=True)
    assert sp.expand(2*X*Y*((X*Y+1/(X*Y))-Y*(X+1/X)/2)
                     -((X**2-1)*Y**2+2)) == 0
    # Three shifts (ordinary and centered gamma-zero/ordinary sides) and two histories.
    c1,c2,t1,t2,d1,d2 = sp.symbols("c1 c2 tau1 tau2 dc1 dc2")
    u,v = sp.symbols("u v")
    assert sp.expand((d1-2*t2)*t1-(d2-2*t1)*t2-(d1*t1-d2*t2)) == 0
    assert sp.expand((c1+u)*(t2+v)-c1*t2-u*(t2+v)-c1*v) == 0
    assert Fraction(13,25)*16/2 == Fraction(104,25)
    assert Fraction(13,25)*16/8 == Fraction(26,25)
    for rate, cutoff in ((18,84),(6,30)):
        assert Fraction(3*rate,2)-Fraction(cutoff,3) == -1
    print("Paired thermal weights, signed Gram and telescoping identities, "
          "magnetic price and both logarithmic cutoff rates pass.")


if __name__ == "__main__":
    main()
