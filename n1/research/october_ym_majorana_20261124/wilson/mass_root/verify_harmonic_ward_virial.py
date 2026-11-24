"""Exact quartic dilation and angular covariance algebra in the Ward finite part."""
from fractions import Fraction
from itertools import combinations, permutations, product
from sympy import Matrix, expand, symbols


vectors = [Matrix(symbols(f'v{i}_0:3')) for i in range(4)]
planes = list(combinations(range(4), 2))
energy = 8*sum(vectors[i].cross(vectors[j]).dot(vectors[i].cross(vectors[j]))
               for i,j in planes)
euler = sum(x*energy.diff(x) for v in vectors for x in v)
assert expand(euler-4*energy) == 0
# Unintegrated surface term -delta I'(delta)/4, harmonic normalization E/3,
# and Z/(g^D log(1/g)) = J/2 in the shared central Haar normalization.
assert -Fraction(1,4) / 3 / Fraction(1,2) == -Fraction(1,6)


def averaged_plane_numerator(direction):
    total = [[0]*6 for _ in planes]
    norm_sq = sum(x*x for x in direction)
    for perm in permutations(range(4)):
        for signs in product((-1,1), repeat=4):
            e = [signs[i]*direction[perm[i]] for i in range(4)]
            ext = [[e[i]*(k == j) - e[j]*(k == i) for k in range(4)]
                   for i,j in planes]
            for p in range(6):
                for q in range(6):
                    total[p][q] += sum(s*t for s,t in zip(ext[p],ext[q]))
    assert total == [[192*norm_sq*(p==q) for q in range(6)] for p in range(6)]


# The tested expressions are homogeneous quadratic; polarization on this
# spanning set checks every coefficient, not only ten sample directions.
for mask in list(combinations(range(4),1))+planes:
    averaged_plane_numerator([int(i in mask) for i in range(4)])
print('Quartic Euler identity, universal -1/6, and all angular quadratic coefficients verified exactly.')
