"""Exact Hermitian expansion, including an oriented zero and a surviving cofactor."""

from fractions import Fraction as F
from sympy import I, Matrix, Rational, eye


def verify():
    d = Rational(1,2592)
    # Noncommuting Hermitian and skew-Hermitian parts.
    wilson = Matrix([[2,1],[1,1]])
    skew = Matrix([[I,1],[-1,0]])
    assert wilson.is_positive_definite and skew.H == -skew
    assert skew*wilson != wilson*skew
    zero = wilson + skew
    for b in (d,2*d):
        for x,y in ((-d,0),(d/2,0),(d,0),(-d,d*d/8)):
            donor = zero+b*eye(2)
            shifted = zero+(x+I*y)*eye(2)
            difference = donor.H*donor-shifted.H*shifted
            predicted = (2*(b-x)*wilson + (b*b-x*x-y*y)*eye(2)
                         + I*y*(zero-zero.H))
            assert (difference-predicted).applyfunc(lambda z:z.expand()) == Matrix.zeros(2)
            if y==0 or b==2*d:
                assert difference.is_positive_semidefinite
    # Two oriented skew pairs. At the lower endpoint the second pair is zero.
    def pf(m):
        return (m+d/2)*(m+d)
    assert pf(-d)==0 and pf(-3*d/4)<0<pf(d)
    assert 0 < abs(-d+d/2) <= pf(d)/d
    assert F(39,16)-F(4,3)==F(53,48)
    # For 0 < d <= 1/4, sqrt(2-d) > 1 >= 1-2d.
    assert 2-F(1,4) > 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    verify()
    print('Squared-operator expansion, oriented zero, surviving cofactor and disk constants passed.')
