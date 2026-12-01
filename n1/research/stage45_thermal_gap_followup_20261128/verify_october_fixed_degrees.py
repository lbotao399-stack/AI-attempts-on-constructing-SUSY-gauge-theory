"""Check the source-cumulant formula with exact rational exterior arithmetic."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod


def multiply(left, right):
    out = defaultdict(F)
    for a, lhs in left.items():
        for b, rhs in right.items():
            if not a & b:
                inversions = sum((b & ((1 << i) - 1)).bit_count()
                                 for i in range(8) if a & (1 << i))
                out[a | b] += (-1)**inversions * lhs * rhs
    return {i: v for i, v in out.items() if v}


def add(out, source, weight):
    for key, value in source.items():
        out[key] += weight * value


def exterior_log(states, weights):
    mean = defaultdict(F)
    for state, probability in zip(states, weights):
        form = {(1 << i) | (1 << j): v for (i, j), v in state.items()}
        power = {0: F(1)}
        for k in range(5):
            add(mean, power, probability / factorial(k))
            power = multiply(power, form)
    assert mean.pop(0) == 1
    result, power = defaultdict(F), mean
    for k in range(1, 5):
        add(result, power, F((-1)**(k-1), k))
        power = multiply(power, mean)
    return result


def partitions(items):
    if not items:
        yield []
        return
    first, *tail = items
    for rest in partitions(tail):
        yield [(first,), *rest]
        for j, block in enumerate(rest):
            yield [*rest[:j], (first, *block), *rest[j+1:]]


def pairings(items):
    if not items:
        yield [], 1
        return
    first, *tail = items
    for j, other in enumerate(tail):
        for pairs, sign in pairings(tail[:j] + tail[j+1:]):
            yield [(first, other), *pairs], (-1)**j * sign


def cumulant(edges, states, weights):
    result = F()
    for groups in partitions(edges):
        means = [sum(weight * prod(state.get(edge, 0) for edge in group)
                     for weight, state in zip(weights, states))
                 for group in groups]
        result += (-1)**(len(groups)-1) * factorial(len(groups)-1) * prod(means)
    return result


def check(states, weights):
    actual, count = exterior_log(states, weights), 0
    for degree in (2, 4, 6, 8):
        for items in combinations(range(8), degree):
            mask = sum(1 << i for i in items)
            wanted = sum(sign * cumulant(edges, states, weights)
                         for edges, sign in pairings(items))
            assert actual[mask] == wanted
            count += 1
    return actual, count


def main():
    edges = list(combinations(range(8), 2))
    states = [{(i, j): F(((k+2)*(i+3)+j*j) % 17 - 8, k+i+j+1)
               for i, j in edges} for k in range(4)]
    _, first = check(states, [F(k, 10) for k in range(1, 5)])
    independent = []
    for left, right in product(range(2), repeat=2):
        combined = {e: states[left][e] for e in edges if e[1] < 4}
        combined.update({e: states[right+2][e] for e in edges if e[0] >= 4})
        independent.append(combined)
    logarithm, second = check(independent, [F(1, 4)] * 4)
    cross = [v for mask, v in logarithm.items() if mask & 15 and mask & 240]
    assert cross and all(v == 0 for v in cross)
    print(f"{first+second} exact support coefficients through degree eight")
    print(f"{len(cross)} mixed-support coefficients vanish on the product fixture")


if __name__ == "__main__":
    main()
