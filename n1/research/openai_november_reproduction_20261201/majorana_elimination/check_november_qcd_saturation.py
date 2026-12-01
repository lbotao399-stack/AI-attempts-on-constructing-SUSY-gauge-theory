"""Exact exterior-coefficient replay in the QCD paired Berezin orientation."""

from fractions import Fraction
from itertools import combinations, product


def sign(left, right):
    inversions = 0
    while left:
        bit = left & -left
        inversions += (right & (bit - 1)).bit_count()
        left -= bit
    return (-1) ** inversions


def wedge(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if not a & b:
                result[a | b] = result.get(a | b, 0) + sign(a, b) * x * y
    return {mask: value for mask, value in result.items() if value}


def multiply_factors(factors):
    value = {0: 1}
    for factor in factors:
        value = wedge(value, factor)
    return value


def gaussian_terms(terms):
    for size_two_blade, coefficient in terms:
        if coefficient:
            yield {0: 1, size_two_blade: coefficient}


def check():
    # C = diag(J,-J), J_12=1. The packet has one such block per color and site.
    charge = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
    dimension = len(charge)
    full = (1 << dimension) - 1
    flavors = 6
    top = (1 << (2 * dimension * flavors)) - 1
    spectator = top ^ ((1 << (2 * dimension)) - 1)
    # Dirac mode i uses bits 2i and 2i+1, hence the donor top has coefficient +1.
    psi = [1 << (2*i) for i in range(dimension)]
    bar = [1 << (2*i+1) for i in range(dimension)]
    xi, eta = [], []
    for i, row in enumerate(charge):
        j = next(j for j in range(dimension) if row[j])
        # B=C^{-T}bar^T=C bar^T in this frame. Factors omit sqrt(2) and i.
        xi.append({psi[i]: 1, bar[j]: row[j]})
        eta.append({psi[i]: 1, bar[j]: -row[j]})
    rank_two = [[j-i for j in range(dimension)] for i in range(dimension)]
    dense = [[0, 2, 3, -7], [-2, 0, 5, 1], [-3, -5, 0, 4], [7, -1, -4, 0]]
    cases = 0
    for skew in (charge, dense, rank_two):
        # CD=skew and C^{-1}=-C.
        dirac = [[-sum(charge[i][k] * skew[k][j] for k in range(dimension))
                  for j in range(dimension)] for i in range(dimension)]
        physical = multiply_factors(gaussian_terms(
            ((1 << i) | (1 << j), -skew[i][j]) for i, j in combinations(range(dimension), 2)))
        if skew is charge:
            assert -physical[full] == 1  # Pf(C)=-1 in the ordered spin frame.
        if skew is rank_two:
            assert not physical.get(full, 0)
        previous_blades = set()
        for marked in product([False, True], repeat=dimension):
            slots = [i for i, selected in enumerate(marked) if selected]
            degree = len(slots)
            mask = sum(1 << i for i in slots)
            insertion = multiply_factors([xi[i] for i in slots] + eta + [{spectator: 1}])
            assert len(insertion) == 2 ** (dimension-degree)
            assert {abs(x) for x in insertion.values()} == {2 ** degree}
            assert previous_blades.isdisjoint(insertion)
            previous_blades.update(insertion)
            assert sum(x*x for x in insertion.values()) == 2 ** (dimension+degree)
            # Every complementary donor basis monomial realizes this dual norm.
            for blade, value in insertion.items():
                assert abs(wedge({top ^ blade: 1}, insertion)[top]) == abs(value)
            result = insertion
            for flavor in range(flavors):
                shift = 2 * dimension * flavor
                terms = (((psi[j] | bar[i]) << shift,
                          dirac[i][j] * sign(psi[j], bar[i]))
                         for i in range(dimension) for j in range(dimension))
                for factor in gaussian_terms(terms):
                    result = wedge(result, factor)
            expected = wedge(physical, {mask: 1}).get(full, 0)
            if degree % 2:
                assert expected == result.get(top, 0) == 0
            else:
                # Pf(C)=-1, det(C)=1 and i^4=1. Both sides have orientation -1.
                assert Fraction(result.get(top, 0), 2 ** ((dimension+degree)//2)) == expected
            cases += 1
    return cases


if __name__ == "__main__":
    print(f"PASS {check()} six-flavor exterior projections, including singular Gaussian")
