"""Exact six-coordinate check of both orientations and every shifted source degree."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial


def sign(indices):
    return (-1) ** sum(
        a > b for offset, a in enumerate(indices) for b in indices[offset + 1:]
    )


def add(left, right):
    result = left.copy()
    for mask, coefficient in right.items():
        result[mask] = result.get(mask, 0) + coefficient
    return {mask: value for mask, value in result.items() if value}


def scale(poly, factor):
    return {mask: factor * value for mask, value in poly.items() if factor * value}


def multiply(left, right):
    result = {}
    for a, lvalue in left.items():
        for b, rvalue in right.items():
            if a & b:
                continue
            inversions = sum(
                (b & ((1 << i) - 1)).bit_count()
                for i in range(a.bit_length()) if a & (1 << i)
            )
            key = a | b
            result[key] = result.get(key, 0) + (-1) ** inversions * lvalue * rvalue
    return {key: value for key, value in result.items() if value}


def matchings(indices):
    if not indices:
        yield ()
        return
    for j in range(1, len(indices)):
        for rest in matchings(indices[1:j] + indices[j + 1:]):
            yield ((indices[0], indices[j]),) + rest


one = {0: Fraction(1)}
generators = [{1 << i: Fraction(1)} for i in range(12)]
fine_count = 6
fine_top = (1 << fine_count) - 1
quadratic = {}
for i, j in combinations(range(fine_count), 2):
    coefficient = Fraction((3 * i + 5 * j) % 11 - 5, 1 + (i + j) % 3)
    quadratic = add(quadratic, scale(multiply(generators[i], generators[j]), coefficient))
omega = one
power = one
for n in range(1, 4):
    power = multiply(power, quadratic)
    omega = add(omega, scale(power, Fraction(1, factorial(n))))
normalizer = omega[fine_top]


def integrate(poly):
    full = multiply(omega, poly)
    return {
        key ^ fine_top: value / normalizer for key, value in full.items()
        if key & fine_top == fine_top
    }


covariance = {
    (i, j): integrate(multiply(generators[i], generators[j])).get(0, 0)
    for i in range(fine_count) for j in range(fine_count)
}
means = [
    add(generators[6 + i], scale(generators[6 + ((i + 2) % 6)], Fraction(1 - i, 3)))
    for i in range(fine_count)
]


def shifted_wick(indices):
    total = {}
    oriented_terms = 0
    for count in range(0, len(indices) + 1, 2):
        for paired in combinations(indices, count):
            rest = tuple(i for i in indices if i not in paired)
            source_product = one
            for i in rest:
                source_product = multiply(source_product, means[i])
            for pairs in matchings(paired):
                for reversals in product([False, True], repeat=len(pairs)):
                    signature = []
                    weight = Fraction(1, 2 ** len(pairs))
                    for pair, reverse in zip(pairs, reversals):
                        i, j = reversed(pair) if reverse else pair
                        signature.extend((i, j))
                        weight *= covariance[i, j]
                    weight *= sign(signature + list(rest)) * sign(indices)
                    total = add(total, scale(source_product, weight))
                    oriented_terms += 1
    return total, oriented_terms


terms = 0
for mask in range(1 << fine_count):
    indices = tuple(i for i in (4, 0, 5, 2, 1, 3) if mask & (1 << i))
    original = one
    for i in indices:
        original = multiply(original, add(generators[i], means[i]))
    reconstructed, count = shifted_wick(indices)
    assert reconstructed == integrate(original)
    terms += count
assert any(covariance[i, j] for i in (0, 1) for j in (4, 5))
print(f"64 shifted monomials; {terms} signed oriented choices; exact agreement")
