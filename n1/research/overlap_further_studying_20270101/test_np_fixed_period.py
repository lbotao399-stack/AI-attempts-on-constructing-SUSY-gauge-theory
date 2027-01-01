"""Exact controls for the fixed-box comparison and sublist prescription."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

rng = Random(2031)


def matmul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def transpose(a):
    return [list(row) for row in zip(*a)]


def add(a, b, sign=1):
    return [[x+sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def inv(a):
    (u, v), (w, t) = a
    det = u*t-v*w
    return [[Q(t, det), Q(-v, det)], [Q(-w, det), Q(u, det)]]


def times(n, a):
    return [[x*n for x in r] for r in a]


def congruence(a, b):
    return matmul(matmul(transpose(b), a), b)


eye = [[1, 0], [0, 1]]


def reading():
    return add(eye, [[Q(rng.randint(-4, 4), 128) for _ in range(2)] for _ in range(2)])


bad = 0
for case in range(96):
    steps = [reading() for _ in range(4)]
    # D has two columns lifted into three physical entries.
    # A is a projected linear operation including a killed component.
    Ds = [eye+[[rng.randint(-7, 7), rng.randint(-7, 7)]] for _ in range(5)]
    z = [[[rng.randrange(13)], [rng.randrange(13)]] for _ in steps]
    v = [[0], [0]]
    for i, (m, f) in enumerate(zip(steps, z)):
        L = (3, 3, 9, 9)[i]
        nxt = times(Q(1, L**4), matmul(inv(m), add(v, f, -1)))
        lifted = matmul(Ds[i+1], nxt)
        returned = times(L**4, matmul(Ds[i], matmul(m, lifted[:2])))
        assert add(returned, matmul(Ds[i], f)) == matmul(Ds[i], v)
        v = nxt
    direct = [[0], [0]]
    rev = [[0], [0]]
    for i, f in enumerate(z):
        e = f
        r = f
        for m in steps[i:]:
            e = matmul(inv(m), e)
        for m in reversed(steps[i:]):
            r = matmul(inv(m), r)
        scale = Q(1, prod((3, 3, 9, 9)[i:])**4)
        direct = add(direct, times(scale, e), -1)
        rev = add(rev, times(scale, r), -1)
    assert direct == v
    bad += rev != v
assert bad >= 94

# The fixed-period comparison can use Hermitian parts of forms. Include
# an arbitrarily large skew part and an ill-conditioned bare frame.
for h in range(1, 75):
    C1 = [[3**h, 1], [0, Q(1, 3**h)]]
    U = reading()
    C2 = matmul(C1, inv(U))
    assert matmul(inv(C2), C1) == U
    G2 = [[3, 2**h], [-2**h, 12]]
    G1 = congruence(G2, U)
    assert times(Q(1, 2), add(G1, transpose(G1))) == congruence([[3, 0], [0, 12]], U)
    for v in ([[1], [0]], [[0], [1]], [[-7], [3]]):
        assert matmul(C1, v) == matmul(C2, matmul(U, v))
        assert congruence(G1, v) == congruence(G2, matmul(U, v))

# All minimal orientations. Scale the common spin metric by pi^2,
# and the curl covariance by pi^2 at separation r=1.
def delta(i, j):
    return int(i == j)


def wedge(i, j, k, l):
    return delta(i, k)*delta(j, l)-delta(i, l)*delta(j, k)


def H(i, j):
    return (2-8*int(i == 3))*delta(i, j)


def curvature(i, j, k, l):
    return (H(i, k)*delta(j, l)-H(j, k)*delta(i, l)
            - H(i, l)*delta(j, k)+H(j, l)*delta(i, k))


pairs = list(combinations(range(4), 2))
for p, q in product(pairs, repeat=2):
    assert -3*wedge(*p[::-1], *q) == 3*(p == q)
    even = (-1)**(3 in p)
    for a, b in product(range(4), repeat=2):
        actual = 3*even*curvature(*p, *q)*delta(a, b)
        assert actual == 12*(p == q and a == b)

# Test the diagonal chain rule over polynomial monomials. The first
# operation acts on a single external argument before restricting.
tested = 0
wrong = 0
for a, b, c in product(range(7), repeat=3):
    for x in (-3, -1, 2):
        def power(k, derivative):
            if k < derivative:
                return 0
            return prod(range(k-derivative+1, k+1))*x**(k-derivative)

        d = sum(power(a, int(i == 0))*power(b, int(i == 1))*power(c, int(i == 2))
                for i in range(3))
        assert d == power(a+b+c, 1)
        wrong += power(a, 1)*power(b, 0)*power(c, 0) != d
        tested += 1
assert wrong > tested//2

# Check the volume factors and the common half-disk inequalities.
assert Q(5, 16)+Q(1, 100) < Q(1, 3)
assert Q(11, 30)+Q(1, 40) < Q(1, 2)
assert Q(5, 400)+Q(1, 100) < Q(1, 40)
for m in range(1, 48):
    M = 9**m
    assert Q(M**4, (3**m)**12) == Q(1, M**2)
print(f"Fixed period passed, 6+24 directions, {bad} wrong inverse orders, "
      f"{wrong}/{tested} wrong diagonal derivatives detected, 74 congruences")
