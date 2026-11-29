"""Exact shell constants and mixed probe numerator identity."""
from fractions import Fraction
from math import factorial
import sympy as sp


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every inequality and identity is checked.")
    assert 3*2*2*3*2*4*(6*6+7) < 2**14
    assert 24*60**2 < 2**17 and 26 < 2**5
    q = Fraction(3,5)
    assert factorial(7)*q/(1-q)**8 < 2**23
    u, e, b, de, db, mixed = sp.symbols("u e b de db mixed")
    et = (-de,e)
    bt = (-mixed,0)
    es = (de-mixed,-e)
    bs = (-db+mixed,-b)
    tau = [(1-u)*a+u*c for a,c in zip(et,bt)]
    current = [(1-u)*a+u*c for a,c in zip(es,bs)]
    result = current[1]*tau[0]-current[0]*tau[1]
    expected = (1-u)**2*e*mixed+u*(1-u)*(e*db+b*de)+u**2*b*mixed
    assert sp.expand(result-expected) == 0
    print("Three positive Bernstein factors and the complete N^-8 spatial shell price pass.")


if __name__ == "__main__":
    main()
