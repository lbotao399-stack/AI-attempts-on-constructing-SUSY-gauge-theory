"""Exact sparse Pfaffian source, zero-tag, and excursion replay."""

from fractions import Fraction as Q
from itertools import combinations, product


def multiply(a, b):
    result = {}
    for m, x in a.items():
        for n, y in b.items():
            if m & n:
                continue
            inversions = sum((n & ((1 << i) - 1)).bit_count()
                             for i in range(m.bit_length()) if m & (1 << i))
            key = m | n
            result[key] = result.get(key, Q(0)) + (-1)**inversions * x*y
    return {key: value for key, value in result.items() if value}


def gaussian(entries):
    result = {0: Q(1)}
    for (i, j), value in entries.items():
        result = multiply(result, {0: Q(1), (1 << i) | (1 << j): -value})
    return result


def add(a, b):
    result = a.copy()
    for key, value in b.items():
        result[key] = result.get(key, 0) + value
    return result


def ordered_row_polynomial(rows, choice):
    # The source coefficient uses the original declared order throughout.
    result = {0: Q(1)}
    for i in choice:
        result = multiply(result, rows[i])
    return result


def check_ordered_sparse_sources():
    n = 8
    top = (1 << n) - 1
    reference = {(0, 1): Q(2), (2, 3): Q(1),
                 (4, 5): Q(1), (6, 7): Q(3, 2)}
    transitions = [
        {(0, 1): Q(-2)},
        {(0, 1): Q(-5)},
        {(0, 1): Q(-2), (0, 3): Q(3, 2), (1, 2): Q(2, 3)},
        {(0, 2): Q(1, 2), (1, 3): Q(2), (3, 4): Q(-1, 4)},
    ]
    clipped = gaussian(reference)
    assert clipped[top] > 0
    rows = [{1 << i: Q(1), 1 << ((i+3) % n): Q(1, 3)} for i in range(n)]
    checked = singular_saturations = negative_bodies = 0
    for perturbation in transitions:
        actual = gaussian(add(reference, perturbation))
        finite_insertion = gaussian(perturbation)
        reconstructed = multiply(clipped, finite_insertion)
        assert actual == reconstructed
        body = actual.get(top, 0)
        negative_bodies += body < 0
        for degree in range(n+1):
            for choice in combinations(range(n), degree):
                insertions = ordered_row_polynomial(rows, choice)
                lhs = multiply(actual, insertions).get(top, 0)
                rhs = Q(0)
                for mask, value in finite_insertion.items():
                    pair_rows = multiply({mask: value}, insertions)
                    rhs += multiply(clipped, pair_rows).get(top, 0)
                assert lhs == rhs
                checked += 1
                if body == 0 and degree == n:
                    assert lhs != 0
                    singular_saturations += 1
    assert negative_bodies and singular_saturations
    print(f"{checked} exact ordered sparse-source coefficients, "
          f"{negative_bodies} negative-body fixture(s) and "
          f"{singular_saturations} nonzero singular saturations.")


def check_zero_tag_factorization():
    # Tag 1 is shared by opposite-region bonds. Its own probability can
    # vanish on either branch. Enlarging the supports removes both such
    # bonds before the two-region factorization, without dividing by a tag.
    supports = [{0}, {0}, {2}, {2}]
    tag_sets = [{0}, {0, 1}, {1, 2}, {2}]
    tag_dependencies = [{0}, {1}, {2}]
    enlarged = []
    for support, tags in zip(supports, tag_sets):
        sites = set(support)
        for tag in tags:
            sites |= tag_dependencies[tag]
            for next_support, next_tags in zip(supports, tag_sets):
                if tag in next_tags:
                    sites |= next_support
        enlarged.append(sites)
    regions = ({0}, {2})
    removed = {i for i, support in enumerate(enlarged)
               if all(support & region for region in regions)}
    assert removed == {1, 2}

    def marginal(fields, deleted):
        result = Q(0)
        for s in product((0, 1), repeat=3):
            p = tuple(
                (Q(1) if choice == 1 else Q(0)) if u else Q(1, 2)
                for u, choice in zip(fields, s)
            )
            left, right = fields[0], fields[2]
            weights = (1 + left*s[0], (1+2*left) if s[1] else 1,
                       (1+right) if s[1] else 1+3*right, 1+right*s[2])
            factor = p[0]*p[1]*p[2]
            for i, w in enumerate(weights):
                if i not in deleted:
                    factor *= w
            result += factor
        return result

    u, v, uv = (1, 0, 0), (0, 0, 1), (1, 0, 1)
    assert marginal(uv, set()) != marginal(u, set())*marginal(v, set())
    assert marginal(uv, removed) == marginal(u, removed)*marginal(v, removed)
    print("Exact two-region factorization after cutting shared zero-capable tag factors.")


def check_excursion_product():
    q = Q(1, 8)
    weights = {0: 1-2*q, 1: q, 2: q, 3: Q(0)}
    a = Q(5, 2)
    moment = sum(w*a**mask.bit_count() for mask, w in weights.items())
    expansion = Q(0)
    for subset in range(4):
        p = sum(w for mask, w in weights.items() if mask & subset == subset)
        assert p <= q**subset.bit_count()
        expansion += p*(a-1)**subset.bit_count()
    assert moment == expansion <= (1+(a-1)*q)**2
    print(f"Exact correlated two-cell excursion expansion, moment {moment}.")


if __name__ == "__main__":
    check_ordered_sparse_sources()
    check_zero_tag_factorization()
    check_excursion_product()
