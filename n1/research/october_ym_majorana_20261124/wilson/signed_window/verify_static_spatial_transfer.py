"""Exact Wilson seam products and area constants; no floating-point eigenvalues."""
from fractions import Fraction
from itertools import product
from pathlib import Path


def chebyshev(n, x):
    prior, val = 1, x
    for _ in range(1,n):
        prior, val = val, 2*x*val-prior
    return val


def main():
    ap = (Fraction(1,2), -1, Fraction(1,2))
    pp = (1, Fraction(-1,2), Fraction(-1,2))
    count = 0
    for m in (Fraction(-1,2592),Fraction(0),Fraction(1,2592)):
        direct = Fraction(1)
        for perpendicular in product(ap,pp,pp):
            b = 1+m+sum(1-c for c in perpendicular)
            u = b*b+1+sum(1-c*c for c in perpendicular)
            z = u/(2*b)
            assert 1 < z < 6
            num = den = Fraction(1)
            for one in ap:
                num *= u-2*b*one
            for one in pp:
                den *= u-2*b*one
            ratio = num/den
            assert ratio == (chebyshev(3,z)+1)/(chebyshev(3,z)-1)
            direct *= ratio**3
            count += 1
        floor = Fraction(chebyshev(3,6)+1,chebyshev(3,6)-1)
        assert direct > floor**81 > 1
    assert 12*Fraction(18145,81) == Fraction(72580,27)
    fp=Path(__file__).with_name('static_spatial_transfer.md')
    assert all(x==10 or x>=32 for x in fp.read_bytes())
    print(f"PASS {count} exact periodic/antiperiodic Wilson determinants, three masses, adjoint seam bound")


if __name__ == "__main__":
    main()
