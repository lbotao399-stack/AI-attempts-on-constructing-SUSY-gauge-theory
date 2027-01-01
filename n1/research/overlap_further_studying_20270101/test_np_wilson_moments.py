"""Raw Wilson moments: exact nilpotent cumulants and geometric estimates."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def convolve(f, g, n):
    return [sum(f[i]*g[k-i] for i in range(k+1)) for k in range(n+1)]


def even_source():
    for chi, shifted in product((0, 2, 5), (-77, 0, 3109)):
        n = 6  # powers of t squared
        f = [Q(chi**k, factorial(2*k)) for k in range(n+1)]
        g = [Q(shifted**k, factorial(k)) for k in range(n+1)]
        raw = convolve(f, g, n)
        assert 24*raw[2]-3*(2*raw[1])**2 == -2*chi**2
        for a in (f, raw):
            log = [Q(0)]
            for k in range(1, n+1):
                log.append(a[k]-sum(Q(i, k)*log[i]*a[k-i] for i in range(1, k)))
            if a is f:
                ref = log
            else:
                assert ref[2:] == log[2:] and log[1]-ref[1] == shifted


def matchings(sites):
    if not sites:
        yield ()
        return
    for i in range(1, len(sites)):
        for m in matchings(sites[1:i]+sites[i+1:]):
            yield ((sites[0], sites[i]),)+m


def pairs():
    # Fourier coefficients on the two-site circle. Diagonal pairs are exact.
    for d in (2, 4, 6):
        es = list(combinations(range(d), 2))
        for m in matchings(tuple(range(d))):
            for x in product((0, 1), repeat=d):
                w = 1
                for i, j in es:
                    w *= 1-(-1)**(x[i]-x[j])
                if any(x[i] == x[j] for i, j in m):
                    assert w == 0
                for i, j in m:
                    z = (-1)**x[0]
                    assert 2*(1-(-1)**(x[i]-x[j])) == (
                        ((-1)**x[i]-z)-((-1)**x[j]-z))**2


def tails():
    for n in range(1, 64):
        for s in range(n+1):
            theta = Q(1, 3)
            # Use the larger linear majorant in this test.
            assert (n+1)*theta**(n-s) <= s+1
            if s:
                assert sum(theta**(n-1-i) for i in range(s)) <= theta**(n-s)/(1-theta)
    for j in range(2, 26, 2):
        assert j-4+2*(j == 2) >= 0
        assert j-Q(1, 8) > 1


if __name__ == "__main__":
    even_source()
    pairs()
    tails()
    print("Cumulants through order 12, simultaneous pair zeros and 64 scales passed")
