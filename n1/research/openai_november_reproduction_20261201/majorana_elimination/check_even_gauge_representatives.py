"""Exact finite checks for the local inverse and even-word expansion."""
from itertools import combinations
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_averaged_signed_norm import pfaffian


def check_inverse():
    x = sp.Symbol("x")
    s = sp.Rational(1, 2)
    q = (9-s)/(9+s)
    for j in (1, 2, 3, 8):
        denominator = sp.chebyshevt(j, (81+s*s)/(81-s*s))
        assert denominator == (q**j + q**(-j))/2
        residual = sp.chebyshevt(j, (81+s*s-2*x)/(81-s*s))/denominator
        polynomial = sp.Poly(sp.cancel((1-residual)/x), x)
        assert polynomial.degree() == j-1
        for singular in (0, s/5, s, sp.Rational(7, 4), 9):
            value = polynomial.eval(singular**2)*singular
            assert abs(value) <= sp.Rational(2*j, 9)
            if singular >= s:
                assert abs(value-1/singular) <= 2*q**j/s
        # Left and right singular coordinates differ, including at the zero.
        rotations = sp.Matrix([[3, -4, 0], [4, 3, 0], [0, 0, 5]])/5
        diagonal = sp.diag(0, s, 9)
        matrix = rotations*diagonal
        gram = matrix.T*matrix
        substituted = sum((coefficient*gram**power[0]
                           for power, coefficient in polynomial.terms()), sp.zeros(3))
        assert substituted*matrix.T == sp.diag(*[
            t*polynomial.eval(t*t) for t in diagonal.diagonal()])*rotations.T


def check_filtered_inverse():
    from fractions import Fraction
    from math import comb

    s = Fraction(1)
    k = 9

    def chebyshev(argument):
        older, current = Fraction(1), argument
        for _ in range(1, k):
            older, current = current, 2*argument*current - older
        return current

    denominator = chebyshev((81+s*s)/(81-s*s))
    for singular in (Fraction(0), Fraction(1, 3), s, Fraction(7, 4), Fraction(9)):
        x = singular*singular
        residual = chebyshev((81+s*s-2*x)/(81-s*s))/denominator
        z = 1-residual**2
        assert 0 <= z <= 1
        for count in (2, 4, 8):
            weight = sum(comb(count, hits)*z**hits*(1-z)**(count-hits)
                         for hits in range(count//2, count+1))
            assert weight <= min(1, 2*z)
            if singular == 0:
                assert weight == 0
            else:
                assert weight/singular < 4/s
            if singular >= s:
                assert z >= Fraction(3, 4)
                # For these rational fixtures use the stronger exact tail
                # comparison with the binomial at success probability 3/4.
                tail = sum(Fraction(comb(count, h)*3**h, 4**count)
                           for h in range(count//2))
                assert 0 <= 1-weight <= tail


def check_even_pairs():
    from sympy import Rational as Q
    t = sp.Symbol("t")
    skew = sp.Matrix([[0, 1], [-1, 0]])
    first = sp.diag(skew/4, skew/3)
    second = sp.diag(skew/5, skew/6)
    cross = sp.Matrix([[2, 0, 1, -2], [1, 3, 0, 1],
                       [0, 2, 4, 0], [1, -1, 2, 3]])/100
    covariance = first.row_join(t*cross).col_join((-t*cross.T).row_join(second))
    for count1 in (0, 2, 4):
        for count2 in (0, 2, 4):
            for left in combinations(range(4), count1):
                for right in combinations(range(4), count2):
                    slots = left+tuple(i+4 for i in right)
                    moment = sp.expand(pfaffian(covariance, slots))
                    assert moment.subs(t, 0) == pfaffian(first, left)*pfaffian(second, right)
                    assert moment.subs(t, -t) == moment
    whole = sp.Poly(pfaffian(covariance, tuple(range(8))), t)
    assert whole.nth(2) != 0 and whole.nth(4) == cross.det() != 0
    gamma = Q(9, 16)
    assert max(p*gamma**(p-1) for p in range(1, 12)) == Q(9, 8)
    assert max(p*(p-1)*gamma**(p-2) for p in range(2, 12)) == Q(243, 64)
    assert Q(1, 2)*Q(243, 64)*4 == Q(243, 32)


if __name__ == "__main__":
    check_inverse()
    check_even_pairs()
    check_filtered_inverse()
    print("Four inverse polynomials including zero singular value; 64 even subwords and 15 binomial filter fixtures checked.")
