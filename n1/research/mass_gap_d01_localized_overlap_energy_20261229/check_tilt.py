#!/usr/bin/env python3
"""Finite exact tests of the grouped tilt, ownership and residual action."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from random import Random


def multiply(a, b):
    """Commuting square-zero variables, represented by disjoint bit masks."""
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            out[i | j] = out.get(i | j, 0) + x * y
    return {key: v for key, v in out.items() if v}


def add(a, b, scale=1):
    out = a.copy()
    for i, y in b.items():
        out[i] = out.get(i, 0) + scale * y
    return {key: v for key, v in out.items() if v}


def unify(groups, rng):
    """Merge in a variable order, with an intermediate signed cancellation."""
    records = list(groups)
    while len(records) > 1:
        rng.shuffle(records)
        a, b = records.pop(), records.pop()
        # Subtract the unit at a before attaching to b, then restore it.
        connected_part = multiply(add(a, {0: 1}, -1), b)
        records.append(add(b, connected_part))
    return records.pop()


def faces():
    rng = Random(305)
    tests = collisions = 0
    for n in range(1, 6):
        # Each face may miss the deterministic region, be below the threshold
        # in the region, or contribute its entire positive price.
        inverse = {i: Q((i + 2) ** 2, i + 1) for i in range(n)}
        for state in product(range(3), repeat=n):
            eligible = tuple(i for i, s in enumerate(state) if s == 2)
            supported = sum(1 << i for i in eligible)
            expected = {
                mask: prod(inverse[i]-1 for i in eligible if (mask >> i) & 1)
                for mask in range(1 << n) if (mask & supported) == mask
            }
            direct = prod(inverse[i] for i in eligible)
            for assignment in product(range(3), repeat=n):
                groups = [{0: 1} for _ in range(3)]
                for i in eligible:
                    j = assignment[i]
                    groups[j] = multiply(groups[j], {0: 1, 1 << i: inverse[i]-1})
                value = unify(groups, rng)
                if value != expected or sum(value.values()) != direct:
                    raise ValueError((assignment, state, value, expected))
                tests += 1
                if eligible:
                    # Reusing a selected label in two occurrences cannot be
                    # recovered by substituting one for it before multiplication.
                    bit = 1 << eligible[0]
                    wt = {bit: 1}
                    if sum(multiply(value, wt).values()) == direct * sum(wt.values()):
                        raise ValueError("premature numerical evaluation escaped")
                    collisions += 1
    return tests, collisions


def reserve():
    count = 0
    for units, order in product(range(1, 35), permutations((1, 2, 3, 4))):
        # Integer multiples of t. Split the Wilson row among orientations.
        energy = Q(units ** 2, 2)
        clipped = sum(Q(w, 10) * (energy - Q(units, 8)) for w in order)
        strong = units >= 8
        charged = Q(15, 16) * energy if strong else 0
        if clipped - charged < energy/32:
            raise ValueError((units, order, clipped, charged))
        if strong and clipped - 2*charged >= energy/32:
            raise ValueError("double spending should violate the reserve")
        count += 1
    return count


if __name__ == "__main__":
    total, wrong = faces()
    rows = reserve()
    print(f"Grouped face tests {total}, premature evaluations rejected {wrong}, row tests {rows}")
