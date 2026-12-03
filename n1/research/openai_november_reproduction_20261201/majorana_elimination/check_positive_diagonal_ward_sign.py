"""Exact eight-reading Wilson Ward sign certificate on two thermal energies."""
from itertools import product

import sympy as sp


def check_certificate():
    q = sp.Symbol("q", real=True)
    electric = sp.Rational(3, 4)
    magnetic = sp.Rational(4, 3)
    n = 12

    def slopes(node):
        return (node**2-1)/2, (node**n-node**(n+2))/2

    e_plus, e_minus = slopes(electric)
    b_plus, b_minus = slopes(magnetic)
    constant = b_plus*e_minus - b_minus*e_plus
    cross = (e_minus-b_minus)*(q**2-1) + (b_plus-e_plus)*(q**n-q**(n+2))

    def price(node):
        return 4*(q**2-node**2)*(q**n-node**n) + (1+q**(n+2))/32

    first, second = price(electric), price(magnetic)
    for polynomial in (first, second, 16*first*second-cross**2):
        exact = sp.Poly(polynomial, q, domain=sp.QQ)
        assert exact.eval(0) > 0 and exact.count_roots(0,sp.oo) == 0
    upper = constant + first.subs(q,electric) + second.subs(q,magnetic)
    assert upper == -sp.Rational(35579170732795975,41085390865563648)

    # All four square roots in the independent neighboring-clock bounds are 1.
    assert electric*magnetic == 1
    assert constant + abs(e_minus-b_minus) + abs(b_plus-e_plus) > 0
    assert constant <= upper < 0
    assert constant == -sp.Rational(13778434811534575, 5135673858195456)
    for node in (electric, magnetic):
        assert cross.subs(q,node) == -sp.Rational(13778434811534575, 2567836929097728)
    check_perturbed_diagonals(q, n, electric, magnetic, first, second)
    print("Three rational half-line root counts and the negative upper bound passed.")


def check_perturbed_diagonals(q, n, electric, magnetic, first, second):
    orders = (0, 2, n, n+2)
    radius = sp.Rational(1, 1024)
    reference = [[node**j for j in orders] for node in (electric, magnetic)]
    added = radius*sum(q**j for j in orders)/2
    prices = [[sp.Poly(price+added, q).nth(j) for j in orders] for price in (first, second)]
    bounds = []
    for signs in product((-1,1), repeat=8):
        e, b = [[v+radius*sgn for v,sgn in zip(row, part, strict=True)]
                for row,part in zip(reference, (signs[:4],signs[4:]), strict=True)]
        e_plus, e_minus = (e[1]-e[0])/2, (e[2]-e[3])/2
        b_plus, b_minus = (b[1]-b[0])/2, (b[2]-b[3])/2
        cost = sum(c*v for price,row in zip(prices,(e,b),strict=True)
                   for c,v in zip(price,row,strict=True))
        bounds.append(b_plus*e_minus-b_minus*e_plus+cost)
    assert max(bounds) == -sp.Rational(197322696728696209, 438244169232678912)
    assert max(bounds) < -sp.Rational(9,20)

    weight = sp.Rational(1,131072)
    for own, other in (reference, reference[::-1]):
        interior = [(1-weight)*a+weight*b for a,b in zip(own,other,strict=True)]
        assert all(abs(a-b)<radius for a,b in zip(own,interior,strict=True))
        m0, m2, mn, last = interior
        assert m2**n < m0**(n-2)*mn**2 and mn**n < m2**2*last**(n-2)
    print("256 robust price corners and two interior moment lists passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check_certificate()
