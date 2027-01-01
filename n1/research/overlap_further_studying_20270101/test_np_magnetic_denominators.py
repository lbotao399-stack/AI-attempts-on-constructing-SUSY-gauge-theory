"""Exact checks for the magnetic/thermal comparison and normalized derivative."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

rng = Random(1221)
seams = ((1, -1, -1), (-1, 1, -1), (1, 1, 1), (1, 1, 1))
assert all(prod(row) == 1 for row in seams)
assert all(-1 in column for column in zip(*seams))
# Multiplying the two transitions in the opposite order in the defining
# representation changes a central sign, which cancels in conjugation.
X, Y = ((0, 1j), (1j, 0)), ((0, 1), (-1, 0))


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def scale(x, a):
    return tuple(tuple(x*y for y in row) for row in a)


assert mul(X, Y) == scale(-1, mul(Y, X))
for z in (X, Y, mul(X, Y)):
    xy, yx = mul(X, Y), mul(Y, X)
    assert mul(mul(xy, z), yx) == mul(mul(yx, z), xy)

sensitive = 0
for axis, length in product(range(4), range(7)):
    diag = seams[axis]
    basis = list(product(range(3), repeat=length))
    vector = [complex(rng.randint(-9, 9), rng.randint(-9, 9)) for _ in basis]
    squares = [(v.conjugate()*v).real for v in vector]
    val = sum(prod(diag[k] for k in c)*s for c, s in zip(basis, squares))
    twisted = (-1)**length * val
    assert abs(twisted) <= sum(squares)
    sensitive += twisted != val
assert sensitive >= 10

# A and P have arbitrary positive microstate weights, including extra
# zero weights. Multiplication by the same moving scalar must cancel.
def read(weights, trace, beta_prime, removed, removed_prime):
    z = sum(weights)
    dz = beta_prime*sum(w*t for w, t in zip(weights, trace))
    action = sum(w*(6*vol-t) for w, t in zip(weights, trace))/z
    return z/removed, (dz-removed_prime*z)/removed, action


for case in range(141):
    vol = Q(3**(4*(case % 6)))
    bp = 1 + Q(rng.randrange(-10, 11), 3990)
    removed, lp = Q(rng.randint(1, 70), 8), Q(rng.randint(-70, 70), 8)
    def draw():
        return read([0, 0]+[rng.randrange(1, 13) for _ in range(16)],
                    [vol*Q(rng.randrange(-600, 601), 100) for _ in range(18)],
                    bp, removed, lp)
    a, da, ma = draw()
    b, db, mb = draw()
    result = bp*(mb-ma)/vol
    assert (da/a-db/b)/vol == result
    assert -(db*a-b*da)/(a*a) == result*vol*(b/a)

# T_s=(n_s/b_s)^(3/4), b_{s+1}<=2 b_s. Use fourth powers to
# verify both the retained-volume and discarded-winding comparisons.
for L, depth in product((9, 27, 81), range(1, 4000, 3)):
    scale0, level = 1, 0
    while scale0 < depth**5:
        scale0 *= L
        level += 1
    assert scale0**4 <= L**4*depth**20
    assert Q(scale0, 2**level)**6 >= depth**15
print("Magnetic denominators passed, 28 strings, 141 common scalar changes, 3999 scales")
