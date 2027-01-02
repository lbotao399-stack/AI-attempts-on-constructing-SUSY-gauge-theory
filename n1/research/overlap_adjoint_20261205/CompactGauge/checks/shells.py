"""Finite Wick regrouping in both parities and a cubical Bianchi check."""
from fractions import Fraction as Q
from itertools import combinations, product


def patterns(left, odd, allowed):
    # Move a pair together, keeping the original order on all other legs.
    if not left:
        yield (), (), 1
        return
    first, rest = left[0], left[1:]
    for pairs, free, sign in patterns(rest, odd, allowed):
        yield pairs, (first,) + free, sign
    for k, j in enumerate(rest):
        if odd[first] != odd[j] or not allowed(first, j):
            continue
        factor = (-1) ** (odd[first] * sum(odd[h] for h in rest[:k]))
        for pairs, free, sign in patterns(rest[:k] + rest[k+1:], odd, allowed):
            yield ((first, j),) + pairs, free, factor * sign


def weighted(pairs, kernel):
    v = 1
    for i, j in pairs:
        v *= kernel(i, j)
    return v


def wick_test(blocks, coarse, odd, residual, omit_rebase=False):
    def fine(i, j):
        return (i + 3) * (2*j - 1) + 1

    def low(i, j):
        return (i+2) * (j - 4) - 3

    def shift(i, j):
        return residual * (i - j + 3)

    def high(i, j):
        return fine(i, j) - low(i, j)

    def different(i, j):
        return blocks[i] != blocks[j]

    all_legs = tuple(range(len(blocks)))
    direct = 0
    # The actual field covariance is fine + shift. The input Wick order
    # removes just fine on a pair from a single block.
    for pairs, left, sign in patterns(all_legs, odd, lambda i, j: True):
        if left:
            continue
        direct += sign * weighted(pairs,
            lambda i, j: shift(i, j) + int(different(i, j)) * fine(i, j))
    staged = 0
    for edges, free, sign in patterns(all_legs, odd, different):
        component = [coarse[b] for b in blocks]
        for i, j in edges:
            a, b = component[i], component[j]
            component = [a if v == b else v for v in component]
        def rewrite(i, j):
            return not omit_rebase and component[i] == component[j] and different(i, j)
        for joins, remaining, phase in patterns(free, odd, rewrite):
            for last, unused, tau in patterns(remaining, odd, lambda i, j: True):
                if unused:
                    continue
                staged += sign * phase * tau * weighted(edges, high) * weighted(joins, low) * weighted(
                    last, lambda i, j: shift(i, j) + int(component[i] != component[j])*low(i, j))
    return direct, staged


def shells():
    cases = failed = 0
    for blocks in ((0, 1, 2, 3, 0, 1), (0, 0, 1, 1, 1, 2, 3, 3)):
        for odd in product(range(2), repeat=len(blocks)):
            if sum(odd) % 2:
                continue
            for coarse in ((0, 1, 2, 3), (0, 1, 1, 0), (0, 0, 0, 0)):
                for shift in (0, 2):
                    a, b = wick_test(blocks, coarse, odd, shift)
                    assert a == b, (blocks, coarse, odd, shift, a, b)
                    cases += 1
                    if sum(odd) in (0, len(odd)):
                        c, d = wick_test(blocks, coarse, odd, shift, True)
                        failed += int(c != d)
    assert failed > 0
    return cases, failed


def bianchi():
    # Start with unrelated rational edge values on the 4-cube.
    def link(v, j):
        t = sum((l + 2)**2 * x for l, x in enumerate(v))
        return Q((t + j + 4)**3 + (j+5)*t*t, 3 + j)

    def set_axis(v, j, a):
        return v[:j] + (a,) + v[j+1:]

    def face(v, i, j):
        return (link(set_axis(v, j, 0), i) + link(set_axis(v, i, 1), j)
                - link(set_axis(v, j, 1), i) - link(set_axis(v, i, 0), j))

    def transverse(point, k, i, j):
        h = next(r for r in range(4) if r not in (k, i, j))
        return sum((point[h] if t else 1-point[h]) *
                   (face(set_axis(set_axis((0,)*4, h, t), k, 1), i, j)
                    - face(set_axis(set_axis((0,)*4, h, t), k, 0), i, j))
                   for t in (0, 1))

    cases = 0
    for point in product((Q(1, 7), Q(2, 3), Q(3, 5)), repeat=4):
        for i, j, k in combinations(range(4), 3):
            x = transverse(point, k, i, j)
            y = transverse(point, i, j, k)
            z = transverse(point, j, k, i)
            assert x+y+z == 0
            assert x or y or z
            cases += 1
    return cases


if __name__ == "__main__":
    count, changed = shells()
    print(f"{count} Wick identities, {changed} mismatches omitting recombination, {bianchi()} cube checks")
