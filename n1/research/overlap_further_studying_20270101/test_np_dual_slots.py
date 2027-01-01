"""Exact finite-dimensional checks of the commutator and graded-block signs."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

# Even and odd spaces have three rows each. C=0 supplies one survivor
# of each parity and C=1,2 each supply a pair with opposite orientations.
c = (0, 1, 2, 0, 1, 2)
n = len(c)


def mat(f):
    return [[Q(f(i, j)) for j in range(n)] for i in range(n)]


def add(a, b, sign=1):
    return mat(lambda i, j: a[i][j]+sign*b[i][j])


def mul(a, b):
    return mat(lambda i, j: sum(a[i][k]*b[k][j] for k in range(n)))


zero = mat(lambda i, j: 0)
d = mat(lambda i, j: int((i, j) in ((4, 1), (2, 5))))
h = mat(lambda i, j: c[i]*d[j][i])
t = mat(lambda i, j: int((i, j) == (3, 0)))
assert add(mul(d, h), mul(h, d)) == mat(lambda i, j: c[i]*int(i == j))


def off(a):
    return mat(lambda i, j: a[i][j]*int(c[i] != c[j]))


def change(a):
    y = add(mul(h, a), mul(a, h))
    return mat(lambda i, j: -y[i][j]/(c[i]-c[j]) if c[i] != c[j] else 0)


def commutator(a, b):
    return add(mul(a, b), mul(b, a), -1)


def conj(x, y, z):
    # (1+g z)^(-1) (d+g x+g^2 y) (1+g z).
    u = add(x, commutator(d, z))
    return u, add(add(y, mul(x, z)), mul(z, u), -1)


def check(seed):
    z = mat(lambda i, j: ((seed*(i+1)*(j+3)+i-j) % 17-8) * int(i//3 == j//3))
    x, y = conj(t, zero, z)
    assert add(mul(d, x), mul(x, d)) == zero
    assert add(add(mul(d, y), mul(y, d)), mul(x, x)) == zero
    u, v = conj(x, y, change(x))
    assert off(u) == zero and u[3][0] == 1
    v2 = add(v, commutator(d, change(v)))
    assert off(v2) == zero
    return off(v) != zero


if __name__ == "__main__":
    hits = sum(check(k) for k in range(17))
    assert hits >= 15
    counts = 0
    for m, l in product(range(25), repeat=2):
        if l > m:
            continue
        assert Q(comb(m, l)*factorial(m-l), factorial(m)) == Q(1, factorial(l))
        counts += 1
    print("Dual slots:", hits, "second changes needed,", counts, "dual multiplicities")
