"""Check the scalar losses in the fixed-input October conditional mean estimate."""

from fractions import Fraction as F

h = F(47, 2592)
L = 32768
A = (1 + 3 / h**2) * F(1, 2**26) + 3 / h**2 * F(20, (L + 1) ** 2)
margin = F(1, 64) - A - F(1, 66)
factor = (F(1, 64) + F(3, 2591)) / margin
assert margin > F(1, 6000) and factor < 101
assert 2 * F(22, 7) ** 2 < 20
if __name__ == "__main__":
    print("Error", A, "margin", margin, "low-count factor", factor)
