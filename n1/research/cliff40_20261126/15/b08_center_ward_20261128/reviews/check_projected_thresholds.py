"""Verify the spin projection of the axial electric and magnetic pole amplitudes."""
from sympy import I, Rational, cancel, diff, eye, factor, kronecker_product, limit, rem, sqrt, symbols, trace
from sympy.physics.matrices import msigma


def verify():
    gamma = [kronecker_product(msigma(3), eye(2))]
    gamma.extend(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3))
    r, e, h, w = symbols('r e h w', positive=True)
    pole = (eye(4) + (w * gamma[0] - I * r * gamma[0] * gamma[3]) / h) / 2
    electric = -e * gamma[0] * gamma[2]
    magnetic = I * r * gamma[3] * gamma[2]
    u = symbols('u', positive=True)
    for sign in (-1, 1):
        projection = (eye(4) + sign * gamma[0]) / 2
        difference = projection * (e * magnetic - (h + sign * w) * electric) * pole
        for entry in difference:
            numerator, denominator = cancel(entry).as_numer_denom()
            assert not denominator.has(w)
            assert rem(numerator, w**2 + r**2 - h**2, w) == 0
        assert cancel(trace(pole * gamma[2] * projection * gamma[2]) - (1-sign*w/h)) == 0
        ratio = (sqrt((2+3*u)/(2+u)) + sign*u**Rational(3, 2)/sqrt(2+u))/(1+u)
        assert limit(diff(ratio, u), u, 0, dir='+') == -Rational(1, 2)

    mass = symbols('mass', positive=True)
    a = 1 + mass + u
    rsq = u * (2-u)
    energy_cosh = (1 + a**2 + rsq) / (2*a)
    assert factor(energy_cosh**2 - 1 - (a-energy_cosh)**2 - rsq) == 0
    endpoint = 1 + Rational(1, 2592)
    assert (endpoint - 1/endpoint)/2 == Rational(5185, 13442112)
    print('Both projected column identities, spin weights, shell slopes and endpoint frequency passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
