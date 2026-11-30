"""Check mandatory marked-sheet powers before summing thermal Wilson paths."""
from fractions import Fraction
from itertools import combinations
from math import factorial


def trace_paths(n, start, marks, max_order):
    # Keep all scalar paths; opposite spin projectors or zero matrix entries
    # can only remove paths. The seam sign records parity of winding.
    states = {(start, 0, 0)}
    for order in range(max_order + 1):
        for site, parity, visits in states:
            if site == start and parity:
                assert order >= n and visits >= len(marks)
            if start != 0:
                continue
            if 0 < site < n:
                mandatory = range(1, site) if parity == 0 else range(site + 1, n)
                assert order >= (site if parity == 0 else n - site)
                assert visits >= len(marks.intersection(mandatory))
        states = {((site + step) % n,
                   parity ^ int(not 0 <= site + step < n),
                   visits + int(site in marks))
                  for site, parity, visits in states for step in (-1, 1)}


def verify():
    terms = 18
    upper = sum(Fraction(3**j, factorial(j)) for j in range(terms))
    upper += Fraction(3**terms, factorial(terms)) / (1 - Fraction(3, terms + 1))
    assert 30*upper < 625
    for n in (5, 6):
        for count in range(n+1):
            for subset in combinations(range(n), count):
                for start in range(n):
                    trace_paths(n, start, set(subset), 2*n+1)
    m, d, p = Fraction(1, 2592), Fraction(1, 400), Fraction(1, 1024)
    q = 1/(1+m)
    radius = (1+m+d)/(1+m)
    alpha = p+(1-p)/radius
    assert q*alpha == (1+p*d/(1+m))/(1+m+d)
    assert q/radius < q*alpha < q
    print("Two thermal cycles, all marked-sheet subsets and both windings passed; 30 exp(3) < 625.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    verify()
