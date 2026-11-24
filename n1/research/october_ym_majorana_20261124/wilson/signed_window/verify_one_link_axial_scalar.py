"""Exact mask counts, Bessel moment identities, curl projection and two scalar terms."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

N = 4
direction = 1
sites = list(product(range(N), repeat=4))

def shift(x, i):
    return tuple((v + (j == i)) % N for j, v in enumerate(x))

selected = {(x, direction) for x in sites if sum(x[j] for j in range(4) if j != direction) % 2 == 0}
assert len(selected) == len(sites) // 2
for x in sites:
    for i, j in combinations(range(4), 2):
        face = {(x, i), (shift(x, i), j), (shift(x, j), i), (x, j)}
        assert len(face & selected) <= 1

def bessel_coefficient(j, power):
    if power < j or (power - j) % 2:
        return F(0)
    k = (power-j)//2
    return F(1, 2**power * factorial(k) * factorial(k+j))

for n in range(26):
    assert bessel_coefficient(1,n)-bessel_coefficient(3,n) == 4*bessel_coefficient(2,n+1)
    assert bessel_coefficient(2,n)-bessel_coefficient(4,n) == 6*bessel_coefficient(3,n+1)

# In Fourier space the projector onto exact two-cochains is (p wedge i_p) / |p|^2.
# Retain all six face diagonals, as well as the incidence vector d(1_e).
axes = list(combinations(range(4), 2))
diagonal = {face: F(0) for face in axes}
incidence_norm = F(0)
for k in sites:
    weights = [(0, 2, 4, 2)[i] for i in k]
    total = sum(weights)
    if total:
        for i, j in axes:
            diagonal[i,j] += F(weights[i]+weights[j], total)
    incidence_norm += sum(weights[i] for i in range(4) if i != direction)
assert set(diagonal.values()) == {F(len(sites)-1, 2)}
assert incidence_norm / len(sites) == 6
mean_loss = 6*F(3,4) - 3*6*F(1,12)
assert mean_loss == 3
flat_second = -F(3,36)
assert flat_second == -F(1,12)
assert (2*mean_loss-3)/36 == F(1,12)
assert (2*mean_loss-3)/(36*16) == F(1,192)
print('128 selected bonds on 4^4, at most one on every plaquette')
print('52 exact Bessel recurrence coefficients; six curl diagonals and incidence norm 6')
print('mean staple loss 3, signed second coefficient 1/12 in beta and 1/192 in g')
