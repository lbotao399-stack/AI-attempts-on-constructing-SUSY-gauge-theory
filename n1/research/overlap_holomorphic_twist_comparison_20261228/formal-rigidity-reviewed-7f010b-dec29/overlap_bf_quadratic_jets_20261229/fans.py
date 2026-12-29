"""Pure BF color and ordinary-derivative fan coefficients.

The two path endpoints carry the output letters. All spokes differentiate
the input at distinct positions in the word. The order-zero and -one
routines in pure_bf.py are independent low-order cross-checks.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod

from pure_bf import B, C, COLORS, Jet, accumulate, add, combine, f, moment, split, sub


@cache
def beta(a, b):
    return Q(factorial(a)*factorial(b), factorial(a+b+1))


@cache
def fan_moment(a, b):
    """Positive beta recursion for an allocation to first and second endpoints."""
    n = len(a)-1
    if not n:
        return Q(1)
    state = {0: Q(1)}
    for j in range(1, n):
        new = defaultdict(int)
        for carry, c in state.items():
            power = a[j-1]+carry
            for k in range(power+1):
                u = beta(n-j+sum(a[j:])+k, power-k)
                v = beta(1+a[j]+b[j], j-1+sum(b[:j])+k)
                new[k] += c*comb(power, k)*u*v
        state = new
    return sum(c*moment(a[-2]+carry, a[-1], n-1+sum(b[:-1]), b[-1])
               for carry, c in state.items())


@cache
def allocation(indices):
    """Total coefficient at each pair of output jets before the exterior contractions."""
    out = defaultdict(int)
    for choices in product(*(split(t) for t in indices)):
        left, factors = zip(*choices, strict=True)
        right = [sub(t, x) for t, x in zip(indices, left, strict=True)]
        coefficient = prod(factors)*fan_moment(tuple(map(sum, left)), tuple(map(sum, right)))
        out[(sum(s for s, _ in left), sum(t for _, t in left))] += coefficient
    return dict(out)


@cache
def chain(colors):
    """Matrix product of the adjoint alternating matrices in path order."""
    edges = []
    for d in COLORS:
        r = d
        weight = 1
        for a in colors:
            if a == r:
                break
            e = 3-a-r
            weight *= f(a, r, e)
            r = e
        else:
            edges.append((d, r, weight))
    return tuple(edges)


@cache
def spokes(active):
    """Sum all orders on one fixed subset, including equal letters with multiplicity."""
    n = len(active)-1
    ghosts = sum(x.parity for x in active)
    if ghosts > 1:
        return {}
    channels = ((C, C, -1),) if ghosts else ((B, C, 1), (C, B, -1))
    total = (sum(x.index[0] for x in active), sum(x.index[1] for x in active))
    coeff = defaultdict(int)
    for order, count in Counter(permutations(active)).items():
        path = chain(tuple(x.color for x in order))
        if not path:
            continue
        for i, c in allocation(tuple(x.index for x in order)).items():
            for d, e, sign in path:
                coeff[(d, e, i)] += c*sign*count
    out = {}
    for (d, e, i), c in coeff.items():
        if not c:
            continue
        for k in range(n+1):
            x = add(i, (n-k, k))
            y = add(sub(total, i), (k, n-k))
            factor = Q((-1)**(n+1+k)*comb(n, k), 2)*c
            for left, right, orientation in channels:
                accumulate(out, (Jet(left, d, x), Jet(right, e, y)), factor*orientation)
    return out


def fan_word(n, word, relative=True):
    """Apply a fan to every subset. At most one active input is an odd letter."""
    out = {}
    if n < 0:
        raise ValueError("negative fan order")
    if n >= len(word) or n > sum(x.parity == B for x in word):
        return out
    for subset in combinations(range(len(word)), n+1):
        active = tuple(word[i] for i in subset)
        if sum(a.parity for a in active) > 1:
            continue
        parity = sum(sum(x.parity for x in word[:i]) for i in subset if word[i].parity)
        rest = tuple(x for i, x in enumerate(word) if i not in subset)
        for pair, c in spokes(active).items():
            if relative and n == 0 and any(x.parity and x.index == (0, 0) for x in pair):
                continue
            accumulate(out, pair+rest, -c if parity % 2 else c)
    return out


def fan(n, p, relative=True):
    return combine(*((c, fan_word(n, w, relative)) for w, c in p.items()))
