"""Finite controls for the descending-row spectral interval, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root. These exact rational tests
do not establish the entropy, locality, or limiting spectral estimates.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

counts = Counter()
rng = Random(20261224)


def check(topic, condition):
    if not condition:
        raise AssertionError((topic, counts[topic]))
    counts[topic] += 1


# Unit quaternions with rational coordinates, including rotations on
# different axes. Products always act on the left in the recorded order.
basis = [tuple(F(int(i == j)) for i in range(4)) for j in range(4)]
one = basis[0]


def mul(q, p):
    a, b, c, d = q
    w, x, y, z = p
    return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
            a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def turn(axis, r):
    return tuple(((1-r*r)*a+2*r*b)/(1+r*r) for a, b in zip(one, basis[axis]))


def prefix(links):
    out = [one]
    for link in links:
        out.append(mul(out[-1], link))
    return out


def change(links, good, step):
    if 2 * sum(good) < len(links):
        return links
    y = prefix(links)
    return [mul(mul(mul(inv(y[i]), step if good[i] else one), y[i]), link)
            for i, link in enumerate(links)]


for n in range(1, 10):
    links = [turn(1+i % 3, F(i+1, 13)) for i in range(n)]
    for sample in range(12):
        mask = [int(rng.randrange(2)) for _ in links]
        axis = 1+sample % 3
        r, s = turn(axis, F(1, 9)), turn(axis, F(-1, 7))
        rotated = change(links, mask, r)
        check("composition", change(rotated, mask, s) == change(links, mask, mul(s, r)))
        check("inverse", change(rotated, mask, inv(r)) == links)
        y, z = prefix(links), prefix(rotated)
        for i in range(n):
            count = sum(mask[:i+1]) if 2 * sum(mask) >= n else 0
            expected = prefix([r] * count)[-1]
            check("all prefixes", z[i+1] == mul(expected, y[i+1]))
            check("chords", sum((a-b)**2 for a, b in zip(links[i], rotated[i])) ==
                  (2-2*r[0] if count and mask[i] else 0))
            if not mask[i]:
                check("held bond", links[i] == rotated[i])
        for reverse in (False, True):
            for vector in basis[1:]:
                answers = []
                for h in basis:
                    q = mul(links[0], mul(h, mul(y[-1], links[-1])))
                    if reverse:
                        q = inv(q)
                    answers.append(mul(mul(q, vector), inv(q)))
                check("four adjoint rotations", all(sum(column) == 0 for column in zip(*answers)))


def tree_edges(origin, delta, width):
    place = width // 3
    point = list(origin)
    while place:
        for direction in range(4):
            for _ in range((delta[direction] // place % 3) * place):
                yield tuple(point), direction
                point[direction] += 1
        place //= 3


# Exhaust every offset in a pair of places with each possible nontrivial
# transverse coordinate. The selected segment must be a common suffix
# of the two coarse steps and avoid all coarser axial lines.
for d in (1, 3, 9):
    origin = tuple((i-2)*9*d for i in range(4))
    exception = 0
    for digits in product(range(9), repeat=4):
        if sum(k != 0 for k in digits) < 2:
            exception += 1
            continue
        delta = tuple(k*d for k in digits)
        edges = list(tree_edges(origin, delta, 9*d))
        axis = edges[-1][1]
        end = tuple(x+y for x, y in zip(origin, delta))
        expected = [(tuple(x - (d-i)*int(j == axis) for j, x in enumerate(end)), axis)
                    for i in range(d)]
        check("last run", edges[-d:] == expected)
        check("transverse exclusion", any((end[j]-origin[j]) % (9*d)
                                           for j in range(4) if j != axis))
        check("one pass", len(set(edges)) == len(edges))
        rest = tuple(rng.randrange(d) for _ in range(4))
        beyond = list(tree_edges(end, rest, d))
        check("descendant", not (set(expected) & set(beyond)))
    check("exceptional offsets", exception == 33)

# Test many nested levels, a wrap and a grid translation, with different
# coarse widths for the two endpoints. No straightened connector is used.
for _ in range(540):
    w0, w = 3, 27
    b, b2 = rng.choice([81, 243]), rng.choice([27, 81, 243])
    period = 32*max(b, b2)
    base = tuple(rng.randrange(period) for _ in range(4))
    offset = tuple(rng.randrange(b) for _ in range(4))
    other = tuple(rng.randrange(b2) for _ in range(4))
    if tuple(v//w for v in offset) == tuple(v//w for v in other):
        continue
    digits = tuple(v//w0 % 9 for v in offset)
    if sum(k != 0 for k in digits) < 2:
        continue
    root = tuple(x+v//w*w for x, v in zip(base, offset))
    word = list(tree_edges(root, tuple(v*w0 for v in digits), w))[-w0:]

    def periodic(edges):
        return {(tuple(v % period for v in point), axis) for point, axis in edges}

    check("nested occurrence", periodic(word) <= periodic(tree_edges(base, offset, b)))
    check("different subcell", not periodic(word) & periodic(tree_edges(base, other, b2)))

# Scalar resolvents and the anticommuting two-spin block of (3).
# Complex rational numbers are pairs with explicitly multiplied entries.
def complex_product(z, w):
    return z[0]*w[0]-z[1]*w[1], z[1]*w[0]+z[0]*w[1]


def resolvent(eigenvalue, r):
    norm = eigenvalue**2+r**2
    return eigenvalue/norm, r/norm


for i in range(-31, 32):
    x = F(i, 31)
    for n in range(1, 36):
        t = F(n, 37)
        b = t*t/(x*x+t*t)
        check("Poisson identity", t*(resolvent(x, t)[1]-resolvent(x, -t)[1])/2 == b)
        check("low block", 0 <= b <= 1 and 2*abs(x)*b <= t)
        check("reference commutator", complex_product(resolvent(1, x), resolvent(-1, x))
              == (-1/(1+x*x), 0))
        # Orthogonal decomposition of a positive contraction on two slots.
        r = F(n-1, 36)
        p = b*x*x+r*(1-x*x)
        variance = (b-r)**2*x*x*(1-x*x)
        check("compression", variance == b*b*x*x+r*r*(1-x*x)-p*p and variance <= p*(1-p))
        check("sign and square", (p*p > 2*(1-p)**2) == ((2-p)**2 < 2))

# Verify the powers used before absorbing logarithms and constant factors.
length, noise, radius = F(17, 16), -F(1, 32), F(1, 8)
t = -length-F(1, 256)
growth = F(1, 512)
check("slab", length-F(3, 2) < -F(1, 8))
check("score", -noise-F(1, 16) == (1-length)/2 == noise)
check("auxiliary displacement", noise-length-t == -F(7, 256))
check("tube", length+7*radius-F(5, 2) == -F(9, 16))
check("large rotation", -radius/2-length-t == -F(15, 256))
check("near cell sum", noise-length-t+F(4, 256)+2*growth == -F(1, 128))
check("small cell", t+length+growth == -growth)
check("low sharp threshold", 2*(-F(11, 10)-t) < -growth)
check("high sharp threshold", F(3, 5)-F(5, 8) < -growth)
for j in range(1, 65):
    check("paired proportion", F(33, 9**4)**j < F(1, 9)**(2*j))
    check("nested trace", prod([9**j]*4)*F(1, 9**(2*j))**2 == 1)
print("PASS", sum(counts.values()), "exact checks")
print(dict(sorted(counts.items())))
