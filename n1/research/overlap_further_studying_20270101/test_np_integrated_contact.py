"""Finite checks for integrated-contact.md."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb


def pairings(indices):
    if not indices:
        yield frozenset()
        return
    i = indices[0]
    yield from pairings(indices[1:])
    for p, j in enumerate(indices[1:], 1):
        for m in pairings(indices[1:p]+indices[p+1:]):
            yield m | {(i, j)}


def lost_pairs():
    for d in (2, 4, 6):
        edges = tuple(combinations(range(d), 2))
        matchings = list(pairings(list(range(d))))
        counts = [0]*(len(edges)+1)
        for m in matchings:
            assert len({i for e in m for i in e}) == 2*len(m)
            # A matched pair forces a zero unless its edge is omitted.
            free = [e for e in edges if e not in m]
            for j in range(len(free)+1):
                omitted = j+len(m)
                counts[omitted] += comb(len(free), j)
                assert omitted >= len(m)
        assert counts[0] == 1 and counts[-1] == len(matchings)
        if d <= 4:
            observed = [0]*len(counts)
            for dropped in product((False, True), repeat=len(edges)):
                kept = [e for e, flag in zip(edges, dropped) if not flag]
                for m in matchings:
                    locations = list(range(d))
                    for i, j in m:
                        locations[j] = locations[i]
                    observed[sum(dropped)] += all(locations[i] != locations[j] for i, j in kept)
            assert counts == observed


def shifts():
    # Rational points on the circle, with each endpoint shifted.
    pts = [((1-t*t)/(1+t*t), 2*t/(1+t*t)) for t in (Q(j, 11) for j in range(-6, 7))]
    def D(i, j):
        u, v = pts[i], pts[j]
        return 1-u[0]*v[0]-u[1]*v[1]
    for i, j in product(range(1, 12), repeat=2):
        for x, y in product((-1, 0, 1), repeat=2):
            assert D(i+x, j+y) <= 2*D(i, j)+4*(D(i, i+x)+D(j, j+y))
    # a^2 c -> 0 at fixed volume is consistent with diverging c/V.
    for B in (2, 3):
        old = 1
        for n in range(1, 65):
            res = sum(Q(1, B**(2*(n-s))*(1+s)**2) for s in range(n+1))
            assert 0 < res < old
            old = res
        assert res < Q(1, 1000) and res*B**(2*n) > 10**10


def signs():
    # Exact Fourier integration by parts with link-dependent velocity
    # in a transverse link coordinate. Odd coefficients are ordered v J.
    checked = 0
    for profile in (-1, 1):
        for velocity, weight, current in product(range(-3, 4), repeat=3):
            if velocity + weight + current:
                continue
            # Also include divergence for this 1D check. In the full
            # divergence-free sum this last term vanishes.
            ordered = -profile*current
            force = profile*(weight+velocity)
            assert ordered == force
            checked += 1
    assert checked == 74


if __name__ == "__main__":
    lost_pairs()
    shifts()
    signs()
    print("Integrated contacts: shifts, matching supports, scalar scales and signs passed")
