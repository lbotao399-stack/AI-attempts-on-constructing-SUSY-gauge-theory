"""Exact finite tests of reflection, cell weights and the endpoint exponent."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def trace_word(word):
    a = ((1, 0), (0, 1))
    for k in word:
        a = mul(a, alphabet[k])
    return abs(a[0][0]+a[1][1])


# A trace of real symmetric factors has the half-reflection property.
# Include zero filled values, indefinite factors and noncommuting colors.
alphabet = (((2, 1), (1, 0)), ((1, -2), (-2, -1)), ((0, 0), (0, 0)))
assert mul(*alphabet[:2]) != mul(*reversed(alphabet[:2]))
counts = 0
for size in (2, 4, 6, 8):
    words = list(product(range(len(alphabet)), repeat=size))
    values = {w: trace_word(w) for w in words}
    filled = [values[(k,)*size] for k in range(len(alphabet))]
    for w in words:
        assert values[w]**size <= prod(filled[k] for k in w)
        for offset in range(size//2):
            rotated = w[offset:] + w[:offset]
            a, b = rotated[:size//2], rotated[size//2:]
            assert values[w]**2 <= values[a+a[::-1]] * values[b+b[::-1]]
            counts += 1


def cells(mask):
    return sum(bool((mask >> i) & 3) for i in range(0, 8, 2))


# Raising Omega to power ten makes the 29/10 endpoint an integer.
r = Q(1, 7)
B = 9


def weight(mask):
    return r**(10*mask.bit_count())*B**(29*cells(mask))


def partitions(mask):
    if not mask:
        yield ()
        return
    low = mask & -mask
    t = mask
    while t:
        if t & low:
            for tail in partitions(mask ^ t):
                yield (t,) + tail
        t = (t-1) & mask


for a, b in combinations(range(1, 256), 2):
    if not (a & b):
        assert weight(a | b) <= weight(a)*weight(b)
npart = 0
for blocks in partitions(255):
    npart += 1
    assert prod(weight(block) for block in blocks) >= (r**20*B**29)**4
assert npart == 4140

# Radius at full exponent, with no residual decay below the probe.
# A radius independent of P(q) violates smallness in the same test.
for P in (3, 17, 103, 1009):
    r0 = Q(1, P**4)
    for T in (1, 3, 81, 3**40):
        # M_(q,l)=T^20, T=1 also covers every l<q.
        p = P*T**2
        g = r0*P/T**9
        h = r0/T**9
        assert p*(g+h) <= Q(1, 2)
        assert 2*p*(g+h)**2 <= 8*r0**2*P**3
    assert P*(P+1) > Q(1, 2)
print(f"Volume: {counts} slab inequalities, {npart} partitions, endpoint radius passed")
