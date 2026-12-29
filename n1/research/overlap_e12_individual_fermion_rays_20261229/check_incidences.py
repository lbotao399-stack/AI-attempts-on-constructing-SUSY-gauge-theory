"""Shared inverses, single generator signs, and exact current compensation."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def mat(f):
    return tuple(tuple(f(i, j) for j in range(3)) for i in range(3))


one = mat(lambda i, j: int(i == j))
zero = mat(lambda i, j: 0)


def mul(a, b):
    return mat(lambda i, j: sum(a[i][k]*b[k][j] for k in range(3)))


def trans(a):
    return mat(lambda i, j: a[j][i])


def neg(a):
    return mat(lambda i, j: -a[i][j])


def rot(axis, x, y):
    return mat(lambda i, j: int(i == j) if axis in (i, j) else
               x if i == j else y if (i-j) % 3 == 1 else -y)


def generator(axis):
    return mat(lambda i, j: 0 if i == j or axis in (i, j) else
               1 if (i-j) % 3 == 1 else -1)


def chain(rows):
    g = one
    for z in rows:
        g = mul(g, z)
    return g


def tangents():
    rng = Random(89122)
    links = [rot(i, Q(3, 5), Q(4, 5)) for i in range(3)]
    links += [rot(i, 0, 1) for i in range(3)]
    flips = [one]+[rot(i, -1, 0) for i in range(3)]
    cases = reversed_count = 0
    for n in range(1, 9):
        for _ in range(12):
            indices = [rng.randrange(len(links)) for _ in range(n)]
            reverse = [rng.choice((False, True)) for _ in range(n)]
            word = [trans(links[i]) if back else links[i]
                    for i, back in zip(indices, reverse, strict=True)]
            g = chain(word)
            check(mul(g, trans(g)) == one, "pair")
            for j in range(n):
                x = generator(rng.randrange(3))
                u = links[indices[j]]
                tangent = mul(x, u)
                if reverse[j]:
                    rev = trans(u)
                    tangent = neg(mul(mul(rev, tangent), rev))
                    check(tangent == trans(mul(x, u)), "inverse")
                    axis = neg(x)
                    before = chain(word[:j+1])
                    reversed_count += 1
                else:
                    axis = x
                    before = chain(word[:j])
                d = chain(word[:j]+[tangent]+word[j+1:])
                left = mul(d, trans(g))
                right = mul(g, trans(d))
                check(left == mul(mul(before, axis), trans(before)), "prefix")
                check(left != zero and left == neg(right), "separate")
                conjugates = [mul(mul(h, left), trans(h)) for h in flips]
                check(mat(lambda i, j: sum(a[i][j] for a in conjugates)) == zero, "average")
                cases += 1
    return cases, reversed_count


def incidences():
    count = singles = 0
    for n in range(1, 10):
        # All positions of a marked subset on one shared equation
        # square. A cross entry is subtracted once, even for two marks.
        for marks in product((0, 1), repeat=n):
            full = sum((i+2)*(j+3) for i in range(n) for j in range(i, n))
            passive = sum((i+2)*(j+3) for i in range(n) for j in range(i, n)
                          if not marks[i] and not marks[j])
            incident = sum((i+2)*(j+3)*(marks[i]+marks[j]-marks[i]*marks[j])
                           for i in range(n) for j in range(i, n))
            check(full-passive == incident, "shared square")
            count += 1
    for i, j in product((0, 1), repeat=2):
        for q, d, g, k in product((Q(1, 5), Q(1), Q(4, 3), Q(3, 2)), repeat=4):
            gauge = d*g
            equation = -1
            corrected = gauge + d*(g-2*k/q)*equation
            fermion = -2*d*k
            actual = -q*i*corrected-j*fermion
            check(actual == 2*d*k*(j-i), "charge")
            check((actual != 0) == (i != j), "one marked member")
            singles += 1
    return count, singles


if __name__ == "__main__":
    a, b = tangents()
    c, d = incidences()
    print(f"PASS {a} marked products ({b} inverse uses), {c} incidence masks, "
          f"{d} compensated charges")
