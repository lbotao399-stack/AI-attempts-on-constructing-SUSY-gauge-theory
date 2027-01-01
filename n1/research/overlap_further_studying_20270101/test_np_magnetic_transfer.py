"""Cut and estimate checks for magnetic-transfer.md. No loop computation."""
from fractions import Fraction as F
from itertools import product

# Positions supplied by Physical §3, including the separate unit.
positions = ((0, 0), (2, 2), (6, 2), (10, 2), (10, 5), (12, 4),
             (14, 2), (14, 5), (16, 4), (16, 7))
assert [p for p in positions if p[0] <= 6 and p[1] % 4 == 0] == [(0, 0)]
for twice_n in range(-6, 7):
    # On this weight space specifically, not just the common beta bound 9.
    beta = 6 + F(twice_n, 2)
    assert beta <= 9
    for twice_grade in range(int(2*beta)+1):
        primitive_w = F(twice_grade - twice_n - 1, 2)
        assert primitive_w <= F(11, 2)
        assert primitive_w + F(1, 2) <= 6

# Drop estimates in normalized profiles, and when only the current has
# a derivative on an unnormalized cutoff.  Include both shape conversions.
for twice_b in range(6, 81):
    b = F(twice_b, 2)
    for sigma, u, extra in [(6, 6, 0), (b+F(7, 2), b+F(1, 2), 3)]:
        theta = u + 1 - F(1, 100)
        assert theta - F(1, 200) - F(2, 100) - F(1, 100) - sigma + extra >= F(9, 10)

# A null vector and an arbitrary unbounded exact component in an
# output. Use the same unit test on the input and output of a shell.
for a, b, c in product(range(-3, 4), repeat=3):
    for m in range(2, 10):
        r = F(1, 3**m)
        smearing = ((1+a*r, b*r), (-b*r, 1+c*r))
        det = smearing[0][0]*smearing[1][1] - smearing[0][1]*smearing[1][0]
        assert det >= F(4, 9)
        exact = a*r**-6
        err = b*r
        out = tuple(u*exact + v*err for u, v in smearing)
        residual = (out[1]*smearing[0][0] - out[0]*smearing[1][0])/det
        assert residual == err
        # Every one-point row killing im(q) has a bounded error.
        assert abs(c*residual) <= 9*r
        scale = F(3**m, 32)
        value = 1 + a*a
        assert scale**-8 * value * (scale**4)**2 == value
print("Magnetic transfer: neutral cut, primitive weight, shell powers and common smearing")
