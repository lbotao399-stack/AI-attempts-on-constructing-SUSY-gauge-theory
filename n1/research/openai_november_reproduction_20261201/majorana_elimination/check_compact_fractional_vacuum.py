"""Cross-check the trace of the flat prefactor by winding sums and lattice Hessians."""
from itertools import combinations_with_replacement
from collections import Counter
from math import cos, factorial, fsum, pi, prod, sin
from mpmath import iv


def winding_trace():
    iv.dps = 42
    correction = iv.mpf(0)
    cutoff = 10
    for momentum in combinations_with_replacement(range(cutoff + 1), 3):
        if not any(momentum):
            continue
        q = 2*iv.pi*iv.sqrt(sum(n*n for n in momentum))
        multiplicity = 6 * 2**sum(n != 0 for n in momentum) // prod(
            factorial(value) for value in Counter(momentum).values())
        correction += multiplicity*2/(q*(iv.exp(q)-iv.exp(-q)))
    # A shell of radius k has at most 26 k² modes; 1/(q sinh q) < 400^-k/(2k).
    k = cutoff + 1
    tail = 13*iv.mpf(k)/400**k / (1-iv.mpf(k+1)/(400*k))
    correction += iv.mpf([0, 1])*tail
    winding = (iv.mpf(2)/3-4*correction)/2
    exact = (iv.pi/2+7*iv.log(2))/(2*iv.pi**2)
    assert winding.a <= exact.a <= exact.b <= winding.b
    coefficient = -6*iv.sqrt(iv.pi/8)*exact
    lower = '-1.223425839658768412'
    upper = '-1.223425839658768410'
    assert iv.mpf(lower) < coefficient < iv.mpf(upper)
    print('limiting fractional vacuum coefficient', lower, upper)


def lattice_trace(period, mu):
    # Evaluate the analytic trace of each four-momentum Hessian before summation.
    mass = mu/period**4
    spatial_orbits = []
    for labels in combinations_with_replacement(range(period//2 + 1), 3):
        cs = tuple(cos(2*pi*n/period) for n in labels)
        sn2 = tuple(sin(2*pi*n/period)**2 for n in labels)
        signs = 2**sum(0 < 2*n < period for n in labels)
        permutations = 6 // prod(factorial(v) for v in Counter(labels).values())
        spatial_orbits.append((cs, sn2, signs*permutations, any(labels)))
    result = 0.25/period**2  # quaternion Haar Jacobian
    for fermion in (False, True):
        slices = []
        for t in range(period):
            time = (2*t+int(fermion))*pi/period
            ct, st2 = cos(time), sin(time)**2
            terms = []
            for spatial, spatial_sin2, multiplicity, nonzero in spatial_orbits:
                if not fermion and not nonzero and t == 0:
                    continue
                cs = (ct, *spatial)
                sn2 = (st2, *spatial_sin2)
                wilson = sum(1-c for c in cs)
                if fermion:
                    w = mass+wilson
                    symbol = w*w+sum(sn2)
                    first2 = 4*sum(s2*(w+c)**2 for s2, c in zip(sn2, cs))
                    second = 2*sum(c*(c+w) for c in cs)
                else:
                    symbol = 2*wilson
                    first2 = 4*sum(sn2)
                    second = 2*sum(cs)
                terms.append(multiplicity*(second/symbol-first2/symbol**2))
            slices.append(fsum(terms))
        result += (2 if fermion else -2)*fsum(slices)/(4*period**2)
    return result


if __name__ == '__main__':
    winding_trace()
    expected = float(((iv.pi/2+7*iv.log(2))/(2*iv.pi**2)).mid)
    for mu in (-769, 0, 769):
        for period in (12, 24, 48):
            observed = lattice_trace(period, mu)
            assert abs(observed-expected) < 75/period**2, (period, mu, observed)
            print('finite lattice', period, mu, format(observed, '.10f'))
