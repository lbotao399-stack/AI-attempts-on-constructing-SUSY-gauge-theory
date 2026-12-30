"""Exact combinatorial checks of the alternating-difference budget."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import json


def main():
    axes = set(range(4))
    cube = list(product((0, 1), repeat=4))
    def signed(b):
        return (-1)**sum(b)

    # A separate, nonsmooth point value for each label over the cube.
    labels = [(None, (3, 3)), (0, (-5, 2)), (1, (4, -8)),
              (2, (5, 7)), (3, (0, -4))]
    def weight(label, b):
        i, values = label
        return values[0 if i is None else b[i]]

    cases = 0
    for k in range(3):
        for entry in product(labels, repeat=k):
            seen = {i for i, _ in entry if i is not None}
            for degree in range(5):
                for monomial in combinations(axes, degree):
                    cost = lambda b: prod(weight(label, b) for label in entry)
                    full = sum(signed(b)*cost(b)*prod(b[i] for i in monomial) for b in cube)
                    grouped = 0
                    for b in cube:
                        if any(b[i] for i in axes-seen):
                            continue
                        grouped += cost(b)*sum(signed(c)*prod(c[i] for i in monomial)
                                              for c in cube if all(b[i]==c[i] for i in seen))
                    assert full == grouped
                    if (axes-seen)-set(monomial):
                        assert not full
                    if degree < 4-k:
                        assert not full
                    cases += 1

    # Leaving a distant read off a recorded coefficient defeats the rule.
    g = lambda b: b[0]*b[1]
    p = lambda b: b[2]*b[3]
    assert sum(signed(b)*g(b)*p(b) for b in cube) == 1
    # Absolute value bound uses all 16 corners and allows arbitrary positive factors.
    fact = lambda b: Q(1 + 13*b[0]*b[3], 7+sum(b))
    a = lambda b: Q((b[0]+b[1])**2*(b[2]+b[3])**2, 17)
    lead = sum(signed(b)*a(b) for b in cube)
    assert lead == Q(4,17) and sum(fact(b)*a(b) for b in cube) >= min(map(fact, cube))*abs(lead)
    # Polynomial exponents, omitting x^o(1) factors.
    power = Q(3,5)
    errors = [Q(4), 1+3*power, 2+2*power, Q(3)]
    gains = [p-4*power for p in errors]
    assert min(gains) == Q(2,5)
    print(json.dumps(dict(assignments=cases, hidden_read=1, signal=str(lead),
                          power_gains=list(map(str,gains))),
                     sort_keys=True,separators=(",",":")))

if __name__ == "__main__":
    main()
