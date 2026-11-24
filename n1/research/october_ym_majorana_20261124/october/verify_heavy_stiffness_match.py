"""Exact four-hop stiffness cancellation and Maxwell coefficients."""
from fractions import Fraction
from math import prod

# E[(chi^2_3 / 4)^n] for the single real fundamental trace defect.
def maxwell_moment(order):
    return Fraction(prod(3 + 2*j for j in range(order)), 4**order)

first = 6 * maxwell_moment(1)
second = 6 * maxwell_moment(2)
assert first == Fraction(9, 2)
assert second == Fraction(45, 8)
assert 2 * second / first == Fraction(5, 2)
for numerator in range(81):
    y = Fraction(numerator, 40)
    q = 1 - y
    assert 4*y - 2*(1 - q*q) == 2*y*y
print('six-plane moments', first, second)
print('matched log partition', 2 * second, 'further stiffness', 2 * second / first)
