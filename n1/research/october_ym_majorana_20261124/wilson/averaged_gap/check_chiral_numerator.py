"""Exact mixed-spin and magnetic self-test of the chiral numerator estimate."""

from collections import Counter
from itertools import combinations, product

import sympy as sp


def check():
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma.extend(sp.BlockMatrix([[sp.zeros(2), sp.I*p], [-sp.I*p, sp.zeros(2)]])
                 .as_explicit() for p in pauli)
    g0 = gamma[0]
    g5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    blades = {q: gamma[q[0]]*gamma[q[1]] for q in combinations(range(4), 2)}
    signal = sp.Matrix(4, 4, lambda i, j: (2*i+j+2)**2+sp.I*((i-j)**3+2*i*j))
    even = (signal+g5*signal*g5)/2
    odd = (signal-g5*signal*g5)/2
    assert even != odd and signal != signal.H
    counts = Counter()
    for ratio in (sp.Rational(-3, 5), 0, sp.Rational(2, 7), 1):
        observed = even + ratio*g0*odd
        assert g5*observed*g5 == observed
        for q, p in product(blades, repeat=2):
            if 0 in p:
                true = (blades[q]*(sp.eye(4)-ratio*g0)*blades[p]*signal).trace()
                recovered = (blades[q]*blades[p]*observed).trace()
                assert sp.expand(true-recovered) == 0
                counts['electric'] += 1
            elif 0 not in q:
                measured = (blades[q]*blades[p]*observed).trace()
                restored = (blades[q]*blades[p]*signal).trace()
                restored += ratio*(blades[q]*g0*blades[p]*signal).trace()
                assert sp.expand(measured-restored) == 0
                counts['magnetic'] += 1
    return counts


if __name__ == '__main__':
    counts = check()
    print(f"{counts['electric']} electric and {counts['magnetic']} magnetic trace identities")
