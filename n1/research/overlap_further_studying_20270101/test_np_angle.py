"""Exact Laurent identities for compensated angular transport in both orientations."""
from fractions import Fraction as F
from itertools import product


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def tr(a, row, col, z, shift=0):
    return tuple(tuple(a[i][j]*z**(col[j]+shift-row[i])
                       for j in range(len(col))) for i in range(len(row)))


def invert(a):
    (b, c), (d, e) = a
    det = b*e-c*d
    return ((e/det, -c/det), (-d/det, b/det))


samples = 0
for sign, z in product((-1, 1), (F(2, 3), F(-5, 4), F(3, 7), F(1))):
    chi = sign
    t = z**(4*sign)
    for r in range(1, 18):
        for j in range((r+1)//4+1):
            source = r*sign
            target = (r+1-4*j)*sign
            assert z**(source+chi-target) == t**j
            for m, n in product(range(-2, 3), repeat=2):
                actual = source + 4*m
                probe = -target + 4*n
                k = (actual + chi + probe)//4
                assert z**(4*k)*z**(source-actual)*z**(-target-probe) == t**j
                samples += 1
    # Invert a non-diagonal ordinary test with both signs
    # of index present in individual entries.
    row, col = (6*sign, 2*sign), (2*sign, 6*sign)
    inp = (5*sign, 9*sign)
    b = ((F(2), F(3)), (F(7), F(13)))
    q = ((F(5), F(-1)), (F(4), F(0)))
    b_z = tr(b, row, col, z)
    j_z = tr(mul(b, q), row, inp, z, chi)
    assert mul(invert(b_z), j_z) == tr(q, col, inp, z, chi)
    # Both integer components of the cubic lift are necessary.
    for raw, word in [(3*sign, 11), (-sign, -11)]:
        assert z**(raw+chi)*z**(3*sign-raw)*word == t*word
    # One contact: T(xy)=xy+1.  The scalar carries the lift of the word.
    transported_raw_scalar = 1 - z**(2*sign)
    assert z**(-2*sign)*(1-transported_raw_scalar) == 1
print(f"Angle transport: {samples} mixed sectors, cofactor conjugation, contact and cubic signs")
