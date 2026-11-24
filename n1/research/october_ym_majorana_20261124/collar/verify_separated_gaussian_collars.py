"""Exact checks of connected multivariate Gaussian coefficient selection."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial


def partitions(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for partition in partitions(rest):
        yield ((first,), *partition)
        for i, block in enumerate(partition):
            yield (*partition[:i], (first, *block), *partition[i + 1:])


def multiply(left, right):
    out = Counter()
    for powers, coefficient in left.items():
        for other_powers, other_coefficient in right.items():
            exponent = tuple(a + b for a, b in zip(powers, other_powers))
            out[exponent] += coefficient * other_coefficient
    return out


def check(vertex_count):
    vertices = tuple(range(vertex_count))
    edges = tuple(combinations(vertices, 2))
    edge_index = {edge: i for i, edge in enumerate(edges)}
    all_partitions = tuple(partitions(vertices))
    constant = (0,) * len(edges)

    @lru_cache(None)
    def gaussian_moment(degrees):
        if not any(degrees):
            return {constant: 1}
        if sum(degrees) % 2:
            return {}
        left = next(i for i in vertices if degrees[i])
        remaining = list(degrees)
        remaining[left] -= 1
        out = Counter()
        for right in vertices:
            choices = remaining[right]
            if not choices:
                continue
            remaining[right] -= 1
            for powers, coefficient in gaussian_moment(tuple(remaining)).items():
                used = list(powers)
                if left != right:
                    used[edge_index[left, right]] += 1
                out[tuple(used)] += choices * coefficient
            remaining[right] += 1
        return out

    def connected(powers):
        reached = {0}
        for _ in range(vertex_count - 1):
            for (i, j), power in zip(edges, powers):
                if power and (i in reached or j in reached):
                    reached.update((i, j))
        return len(reached) == vertex_count

    controls = 0
    total_coefficients = 0
    for degrees in product(range(4), repeat=vertex_count):
        # These are all marked coefficients in the multilinear cumulant
        # for a degree-three polynomial independently at every vertex.
        cumulant = Counter()
        for partition in all_partitions:
            term = {constant: 1}
            for block in partition:
                local = tuple(d if i in block else 0 for i, d in enumerate(degrees))
                term = multiply(term, gaussian_moment(local))
            factor = (-1) ** (len(partition) - 1) * factorial(len(partition) - 1)
            for powers, coefficient in term.items():
                cumulant[powers] += factor * coefficient

        actual = {powers: c for powers, c in cumulant.items() if c}
        wanted = {powers: c for powers, c in gaussian_moment(degrees).items()
                  if connected(powers)}
        assert actual == wanted, (degrees, actual, wanted)
        controls += 1
        total_coefficients += len(actual)

    print(f'{vertex_count} collars: {controls} marked controls, '
          f'{total_coefficients} nonzero connected Taylor coefficients')


if __name__ == '__main__':
    for count in (2, 3, 4, 5):
        check(count)
