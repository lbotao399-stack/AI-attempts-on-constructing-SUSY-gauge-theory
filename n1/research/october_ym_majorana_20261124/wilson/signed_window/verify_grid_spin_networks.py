"""Check normalized SU(2) Haar trace moments by tensor-square multiplicities."""
from fractions import Fraction
from math import comb

multiplicities = {0: 1}
for power in range(33):
    haar_moment = Fraction(multiplicities.get(0, 0), 2**power)
    k = power // 2
    expected = Fraction(0) if power % 2 else Fraction(comb(2*k, k), (k+1)*4**k)
    assert haar_moment == expected
    if power == 2:
        assert 2*haar_moment - 1 == Fraction(-1, 2)
        assert haar_moment == Fraction(1, 4)
    successor = {}
    for twice_spin, count in multiplicities.items():
        successor[twice_spin + 1] = successor.get(twice_spin + 1, 0) + count
        if twice_spin:
            successor[twice_spin - 1] = successor.get(twice_spin - 1, 0) + count
    multiplicities = successor
assert sum((spin+1)*n for spin, n in multiplicities.items()) == 2**33
print("33 Haar trace moments and the double-winding and commutator traces passed.")
