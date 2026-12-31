"""Exact algebraic checks for positive coefficients, saturation and dyadic domination.

The spectra and their mixtures here are test polynomials. They are not a
sampler or an assertion that all multiplicities occur on the SU(2) links.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, prod


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL " + str(msg))


def multiply(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def value(a, z):
    out = Q(0)
    for t in reversed(a):
        out = out*z+t
    return out


def profile(p, r, xs):
    units = 2*(p-r-2*len(xs))
    require(units >= 0 and all(0 < x < 1 for x in xs), "spectrum")
    spectrum = (Q(0),)*(2*r) + xs*4 + (Q(1),)*units
    require(len(spectrum) == 2*p, "slot count")
    a = [Q(0)]*r+[Q(1)]
    for x in xs:
        a = multiply(a, [x, 0, 1-x])
    a += [Q(0)]*(p+1-len(a))
    cap = sum(1-x for x in spectrum)/2
    require(a[r] > 0 and sum(a) == 1, "orientation")
    require(all(2*j >= 2*r and (2*j-2*r) % 4 == 0
                for j, b in enumerate(a) if b), "selection")
    require(bool(a[1]) == (r == 1), "two-mode test")
    for j in range(p-1):
        require((cap-j)*a[j] <= (j+2)*a[j+2], "two-step inequality")
    for m in (Q(-1), Q(0), Q(1, 7), Q(1, 3), Q(1)):
        total = value(a, m)
        require(total**4 == prod(x + m*m*(1-x) for x in spectrum), "fourth power")
        if m <= 0:
            continue
        soft = sum(m*m*(1-x)/(x+m*m*(1-x)) for x in spectrum)
        first = sum(j*c*m**j for j, c in enumerate(a))
        require(2*first == soft*total, "occupation")
    return a


def mixture(a):
    p = len(a)-1
    lifted = [sum(a[j]*comb(p-j, k-j) for j in range(k+1)) for k in range(p+1)]
    for z in (Q(-1), Q(-1, 2), Q(0), Q(1, 7), Q(3)):
        right = sum((1+z)**(p-j) * z**j * c for j, c in enumerate(a))
        require(value(lifted, z) == right, "binomial lift")
    tests = set(min(p, 2**j) for j in range(1, p.bit_length()+1))
    for j in range(1, p+1):
        k = min(p, 2**j.bit_length())
        require(k in tests and j <= k <= 2*j and k % 2 == 0, "sparse window")
        require(lifted[k] >= a[j]*comb(p-j, k-j) >= a[j], "dyadic control")
    means = []
    for m in (Q(1, 27), Q(1, 8), Q(1, 2), Q(4, 5), Q(1)):
        w = [c*m**j for j, c in enumerate(a)]
        require(sum(w) == value(a, m) > 0, "normalization")
        means.append(sum(j*c for j, c in enumerate(w))/sum(w))
        for d in range(p+1):
            require(sum(w[:d+1]) <= 2**d * value(a, m/2), "lower-tail transform")
    require(means == sorted(means), "monotonicity")


def controls():
    # Averaging two polynomials with only imaginary zeros need not preserve
    # that zero locus. The exact factor 1+4z^4 vanishes at (1+i)/2.
    require(1+4*complex(.5, .5)**4 == 0, "zero location")
    # Mixtures with a missing rank-two stratum can still have odd orders.
    a, b = profile(8, 0, (Q(1, 3),)), profile(8, 3, (Q(1, 4),))
    require(a[1]+b[1] == 0 < a[3]+b[3], "odd orders")
    # For p growing, each fixed additive coefficient in
    # (1+z)^p + p^(p^2) z^p is eventually just a binomial.
    # The last coefficient and the first complex zero escape fixed tests.
    for p in (4, 8, 16, 32, 64):
        huge = p**(p*p)
        require(huge > p**(p*(p-1)), "growing exponent")
        require(all(comb(p, j) <= p**j for j in range(p)), "fixed orders")
        require(huge * Q(1, p**p)**p == 1, "vanishing radius")


def run():
    count = 0
    for p in (2, 4, 6, 8, 10, 12):
        total = [Q(0)]*(p+1)
        for h in range(p//2+1):
            for xs in combinations_with_replacement((Q(1, 7), Q(1, 2), Q(8, 9)), h):
                for r in range(p-2*h+1):
                    a = profile(p, r, xs)
                    count += 1
                    total = [c+(r+1)*e for c, e in zip(total, a)]
        mixture(total)
    controls()
    print("PASS", count, "rational mode profiles, six mixtures and three limitation checks")


if __name__ == "__main__":
    run()
