"""Rational sufficiency and small crossing-probability negative control."""
from fractions import Fraction as Q

# Actual inequality on the bookkeeping numbers (not physical inputs).
q, a, b, t = Q(1, 10), Q(1, 20), Q(1, 10), Q(1, 5)
margin = 1 - 2*q - a - b - t
assert margin == Q(9, 20)
assert t/(1-2*q-a-b) == Q(4, 13)

# Each atom has a 2x2 skew pencil with oriented Pfaffian m-root.
# Use m0=-delta, a rare negative atom and a positive atom whose endpoint
# value is even smaller. Crossing attenuation is exact on the rare atom.
p, delta = Q(1, 10_000), Q(1, 100)
m0 = -delta
root_x = -delta/2
negative = m0-root_x
positive = p*abs(negative)/(1-p)
root_good = m0-positive
assert m0 < root_x < 0 and root_good < m0
mabs = p*abs(negative)+(1-p)*positive
m_signed = p*negative+(1-p)*positive
assert abs(negative) == root_x-m0 and m_signed == 0
assert p*abs(negative)/mabs == Q(1, 2)
print(f'sufficient fixture: strict margin={margin}; relative loss ≤ {t/(1-2*q-a-b)}')
print(f'counterexample: P(crossing)={p}, exact attenuation={abs(negative)}, absolute crossing fraction=1/2, signed denominator=0')
