"""Exact two-bond deletion and maximizing increments for parity chains."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def verify_chain(weights, parity):
    # weights[u] is exp(J_u). Rational choices keep the unsquared deletion exact.
    rows = []
    for signs in product((-1, 1), repeat=len(weights)):
        if prod(signs) == parity:
            weight = prod(q**s for q, s in zip(weights, signs))
            rows.append((signs, weight))
    partition = sum(weight for _, weight in rows)
    maximum = max(weight for _, weight in rows)
    for signs, weight in rows:
        # Strict positivity of all actual sheet sums forces the chosen maximizer.
        if all(q**s > 1 for q, s in zip(weights, signs)):
            assert weight == maximum
            assert sum(other == maximum for _, other in rows) == 1

    for u, v in combinations(range(len(weights)), 2):
        probabilities = {}
        deleted = 0
        for signs, weight in rows:
            pair = (signs[u], signs[v])
            probabilities[pair] = probabilities.get(pair, 0) + weight / partition
            deleted += weight / (weights[u]**pair[0] * weights[v]**pair[1])
        def mean(which):
            return sum(prob * prod(pair[i] for i in which)
                       for pair, prob in probabilities.items())
        cov = mean((0, 1)) - mean((0,)) * mean((1,))
        same = probabilities[1, 1]*probabilities[-1, -1]
        opposite = probabilities[1, -1]*probabilities[-1, 1]
        assert cov == 4*(same - opposite)
        for a, b in ((1, 1), (1, -1)):
            root = probabilities[a, b] / (weights[u]**a * weights[v]**b)
            assert root**2 == probabilities[a, b]*probabilities[-a, -b]
        assert abs(cov) <= deleted / partition
        assert deleted == sum(prod(q**s for i, (q, s) in enumerate(zip(weights, signs))
                                   if i not in (u, v)) for signs, _ in rows)
    return len(weights)*(len(weights)-1)//2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    values = (Fraction(1, 3), Fraction(1), Fraction(2))
    count = sum(verify_chain(weights, parity)
                for n in (3, 4, 5)
                for weights in product(values, repeat=n) for parity in (-1, 1))
    print(count, "exact two-sheet deletion inequalities on both parities")
