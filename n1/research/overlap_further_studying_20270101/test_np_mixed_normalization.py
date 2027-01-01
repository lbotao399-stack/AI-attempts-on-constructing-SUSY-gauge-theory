"""Controls for the finite linear algebra in the opposite-flux comparison."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from random import Random

rng = Random(1936)
eye = ((1, 0), (0, 1))


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def transpose(m):
    return tuple(zip(*m))


def inv(m):
    (a, b), (c, d) = m
    det = a*d-b*c
    return ((Q(d, det), Q(-b, det)), (Q(-c, det), Q(a, det)))


# Magnetic planes are a single orbit, while a fixed plane is anisotropic.
D = tuple(tuple((3 if i < 2 else -1) * (i == j) for j in range(4)) for i in range(4))
R = tuple(tuple(rng.randint(-20, 20) for j in range(4)) for i in range(4))
orientations = {}
direct, averaged = 0, 0
pair = lambda x, y: sum(a*b for row, col in zip(x, y) for a, b in zip(row, col))
for p, signs in product(permutations(range(4)), product((-1, 1), repeat=4)):
    U = tuple(tuple(signs[i]*(j == p[i]) for j in range(4)) for i in range(4))
    d = mul(transpose(U), mul(D, U))
    orientations[d] = orientations.get(d, 0) + 1
    direct += pair(d, R)
    averaged += pair(D, mul(U, mul(R, transpose(U))))
assert len(orientations) == 6 and set(orientations.values()) == {64}
assert averaged == direct == 384*sum(R[i][i] for i in range(4))
assert 384*pair(D, R) != direct

# The orientation product remains conditioned after removing the common factor.
# A unipotent matrix with a Jordan component cannot approach a scalar under
# these similarities. Without this condition the implication would fail.
J = ((1, 1), (0, 1))
M = eye
for i in range(1, 101):
    v = Q((-1)**i, (i+4)**2)
    M = mul(M, ((1, v), (v, 1)))
    assert Q(1, 2) < (M[0][0]+M[0][1])/(M[0][0]-M[0][1]) < 2
    c = mul(M, mul(J, inv(M)))
    assert c[0][1] >= 1
    ill = ((1, 0), (0, 2**i))
    assert mul(ill, mul(J, inv(ill)))[0][1] == Q(1, 2**i)

# A common scalar cancels from each difference, including the scalar
# emitted at an earlier level. The derivative uses minus the trace.
for case in range(1, 101):
    d, r, k = 3**(case % 9), Q(case, 101), Q(3*case+1, case)
    a, m = Q(case, 12), Q(2-case, 19)
    common = Q(10**case)
    Dtrace = 4*((r*common-r*(common+m*d**4))/a)
    assert Dtrace == 4*r*d**4*(-m/a)
    assert -k*Dtrace == -4*k*d**4*(-m/a)*r
print("Mixed flux: 384 signed images, 6 seam planes, 100 Jordan controls, 100 traces")
