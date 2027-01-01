"""Exact tests of common reads, polarized logarithms and restored exclusions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, factorial

# Three independent real Gaussian readings. Two hard masks are shared.
# Each tuple has the Gaussian powers followed by the required mask bits.
# The first two sources are distinct occurrences of exactly the same word.
words = (((1, 1, 0), 1), ((1, 1, 0), 1), ((0, 2, 0), 3),
         ((0, 0, 2), 2), ((0, 1, 1), 0), ((2, 0, 0), 0))
size = 1 << len(words)
prob = (F(1, 7), F(2, 9))


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def subs(x):
    y = x
    while y:
        yield y
        y = (y-1) & x


def gaussian(n):
    return 0 if n % 2 else prod(range(1, n, 2))


def example(mask, separate=False):
    powers = [0]*3
    required = 0
    cost = F(1)
    for i in bits(mask):
        a, b = words[i]
        for j in range(3):
            powers[j] += a[j]
        if separate:
            cost *= prod(prob[j] for j in bits(b))
        else:
            required |= b
    return cost*prod(gaussian(n) for n in powers)*prod(prob[j] for j in bits(required))


@lru_cache(None)
def partitions(mask):
    if not mask:
        return [()]
    return [(s,)+t for s in subs(mask) if s & (mask & -mask)
            for t in partitions(mask ^ s)]


def cumulant(m, moment):
    return sum((-1)**(len(t)-1)*factorial(len(t)-1)*prod(moment(s) for s in t)
               for t in partitions(m))


def one(i):
    a, b = words[i]
    return sum(1 << j for j in range(3) if a[j]) | b << 3


@lru_cache(None)
def support(m):
    v = 0
    for i in bits(m):
        v |= one(i)
    return v


def connected(m):
    seen = m & -m
    while True:
        nxt = seen | sum(1 << j for j in bits(m ^ seen) if one(j) & support(seen))
        if nxt == seen:
            return seen == m
        seen = nxt


# Compare a second calculation by exact rational quadrature
# in moments only. Match moments through the largest power in each variable.
# Symmetric nodes 0, +/-1, +/-2 with rational weights.
def quadrature(bound):
    # Interpolate in x^2 and split the two signs equally.
    nodes = list(range(bound//2+1))
    for i in nodes:
        poly = [F(1)]
        for j in nodes:
            if j == i:
                continue
            poly = [(a-j*j*b)/(i*i-j*j)
                    for a, b in zip([F(0)]+poly, poly+[F(0)])]
        weight = sum(c*gaussian(2*l) for l, c in enumerate(poly))
        if i:
            yield i, weight/2
            yield -i, weight/2
        else:
            yield i, weight


qmom = [F(0)]*size
rules = [list(quadrature(sum(a[i] for a, _ in words))) for i in range(3)]
for point in product(*rules):
    x = [i for i, _ in point]
    wt = prod(w for _, w in point)
    for m in range(4):
        prob_m = prod(p if m >> i & 1 else 1-p for i, p in enumerate(prob))
        z = [prod(u**k for u, k in zip(x, a)) if not b & ~m else 0 for a, b in words]
        for s in range(size):
            qmom[s] += wt*prob_m*prod(z[i] for i in bits(s))
assert qmom == [example(i) for i in range(size)]
assert example(3) == prob[0] and example(3, True) == prob[0]**2
assert example(3) != example(1)*example(2)
assert cumulant(3, example) == prob[0]
assert cumulant(7, example) == (3-prob[0])*prob[0]*prob[1]

log = [F(0)]+[cumulant(m, example) for m in range(1, size)]
assert all(connected(m) or log[m] == 0 for m in range(1, size))
assert all(sum(prod(log[d] for d in t) for t in partitions(m)) == qmom[m]
           for m in range(size))

# Exclude a cluster once even if both supplying components touch it.
# For every disjoint pair of forced supports, rebuild the restricted integral
# by multiplying the full moment by the negative exponential.
wrong = 0
checked = 0
for a in range(1, 32):
    for b in range(a+1, 32):
        if a & b:
            continue
        for repeated in (False, True):
            @lru_cache(None)
            def missing(s):
                mult = int(bool(support(s) & a))+int(bool(support(s) & b))
                return -log[s]*(mult if repeated else min(1, mult))

            coeff = [sum(prod(missing(s) for s in t) for t in partitions(m))
                     for m in range(size)]
            for m in range(size):
                result = qmom[m]+sum(qmom[m ^ s]*coeff[s] for s in subs(m))
                expected = F(0) if support(m) & (a | b) else qmom[m]
                if repeated:
                    wrong += result != expected
                else:
                    assert result == expected
                    checked += 1
assert wrong > 0
print(f"Shared reads and polarized logarithms passed, {checked} exclusions, "
      f"{wrong} failures with duplicate subtraction")
