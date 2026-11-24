"""Cardinalities, word bounds and exact two-step native contact composition."""
from fractions import Fraction
from itertools import product

for b in (3, 9):
    sites = tuple(product(range(b), repeat=4))
    free = forest = fixed = 0
    for z in sites:
        for mu in range(4):
            if z[mu] < b - 1 and not any(z[mu + 1:]):
                forest += 1
            elif z[mu] == b - 1 and all(z[nu] == 0 for nu in range(4) if nu != mu):
                fixed += 1
            else:
                free += 1
    assert (forest, fixed, free) == (b**4 - 1, 4, 3 * (b**4 - 1))
    length = 8 * (b - 1) + 1 + b
    print(b, forest, fixed, free, 3 * free, length, length * (length - 1) // 2)

assert 19680 == (81 + 1) * 240
assert Fraction(1, 3) + Fraction(1, 3) * Fraction(1, 2) == Fraction(1, 2)
assert Fraction(1, 3) * Fraction(1, 3) == Fraction(1, 9)
print("two-step contact 1/2; fine physical propagator multiplier 1/9")
