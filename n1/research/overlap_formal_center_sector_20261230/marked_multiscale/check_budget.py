"""Finite rational checks of coefficient transport, support budgets and filters."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import comb, factorial, prod


def site_powers():
    # Each site has three even lines. A repeated line vanishes. Enumerate
    # actual slot assignments, including repeated use of a copy.
    coeff = defaultdict(F)
    for chosen in product((None, 0, 1, 2), repeat=3):
        lines = [i for i in chosen if i is not None]
        if len(lines) != len(set(lines)):
            continue
        coeff[tuple(sorted(lines))] += F(factorial(3 - len(lines)), 6)
    assert len(coeff) == 8 and set(coeff.values()) == {1}
    # Premature identification of two selected copies gives the wrong price.
    assert F(2, 6)**2 != F(1, 6)
    n = 0
    for sites in range(1, 7):
        totals = defaultdict(F)
        for counts in product(range(4), repeat=sites):
            value = prod(comb(3, c) * F(factorial(3-c), 6) for c in counts)
            assert value == prod(F(1, factorial(c)) for c in counts)
            totals[sum(counts)] += value * prod(factorial(c)*comb(3, c) for c in counts)
            n += 1
        assert all(totals[q] == comb(3*sites, q) for q in range(3*sites+1))
    for k in range(23):
        for q in range(23):
            for sig in (1, -1):
                raw = (-1)**(k*(2*k-1)) * (-sig)**q
                assert raw * (-1)**k * sig**k == sig**k * (-sig)**q
                assert (sig*(2*k-2*q)) % 4 == (2*k+2*q) % 4
    return n


def scalar_products():
    # Pairs of record masks and costs in actual square-zero label algebra.
    degrees = (1, 2, 1, 2, 1, 1, 2, 2, 1, 1)
    degree = lambda m: sum(d for i, d in enumerate(degrees) if m >> i & 1)
    scalar = [m for m in range(1, 1 << len(degrees)) if degree(m) % 4 == 0]
    # The first two records can be distant despite both being neutral.
    small = (0b111, 0b111000, 0b1111000000)
    assert degree(small[0]) == degree(small[1]) == 4
    assert degree(small[2]) == 6
    clusters = small
    def residues(mask):
        return sum(degree(mask & cluster) % 4 for cluster in clusters)
    assert residues(small[0] | small[1]) == 0
    cases = 0
    for s in [0] + scalar:
        for m in range(1 << len(degrees)):
            if s & m or (degree(m)+degree(s)) % 4:
                continue
            if m:
                assert degree(m) >= 4
            short = not s or any(s & c == s for c in clusters)
            assert residues(s | m) <= degree(m) + (0 if short else degree(s))
            if s and not m and residues(s):
                assert not short
            cases += 1
    return cases


def scales():
    # Exact R even when the exponent is fractional in the general proof.
    pairs = 0
    for k0 in (5, 10):
        L, n0 = 3**k0, 32*3**5
        for J in range(1, 42):
            ia = n0 * L**J
            rj = n0 * 3**(2*(k0//5)*J)
            ej = F(3, 4)**(J-1)
            for r in range(1, J+1):
                s = J-r
                er = F(3, 4)**(r-1)
                rr = ia // 3**(3*(k0//5)*r)
                weighted = er * F((ia // L**r)**4, rr**4)
                assert weighted == er / 3**(8*(k0//5)*r)
                large = er * L**(4*s) * F(rj, rr)**4
                assert large == ej * F(4, 3)**s * 3**(8*(k0//5)*s)
                assert F(rj**4, 1) * weighted == n0**4 * large
                pairs += 1
    # Sharp small-ball surplus and geometric volume count.
    for p in range(1, 21):
        for k in range(1, 31):
            d = F(1, 4*p*k)
            assert d/2 + p*d**2 <= F(3, 4)*d
    for i in range(26):
        assert sum(81**j for j in range(i+1)) <= F(81, 80)*81**i
    return pairs


if __name__ == "__main__":
    print(json.dumps(dict(site_profiles=site_powers(), neutral_products=scalar_products(),
                          scale_pairs=scales()), sort_keys=True, separators=(",", ":")))
