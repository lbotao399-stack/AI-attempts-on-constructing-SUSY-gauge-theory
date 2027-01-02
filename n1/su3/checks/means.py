"""Digit windows, octet connectors and charged contacts of the physical means."""
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import numpy as np
from finite import close, eye, adj, su3, C

orders = [(0,1,2,3), (1,2,3,0), (2,3,0,1)]


def path(x, n, order):
    p = [i//n*n for i in x]
    while n > 1:
        n //= 3
        for mu in order:
            for _ in range(x[mu]//n % 3):
                for _ in range(n):
                    yield tuple(p), mu
                    p[mu] += 1
    assert tuple(p) == tuple(x)


@lru_cache(maxsize=None)
def rotation(edge):
    return adj(su3(.3))


def tree(x, b, order):
    z = eye(8)
    hops = list(path(x,b,order))
    assert len(hops) == len(set(hops))
    for e in hops:
        z = z @ rotation(e)
    return z


rng = np.random.default_rng(3306)
for x in rng.integers(0,27,(60,4)):
    root = 9*(x//9)
    for order in orders:
        a,b = tree(x,27,order), tree(x,9,order)
        g = tree(root,27,order)
        close(a @ b.T, g)
        c = np.kron(eye(4),a) @ C[:32,:32] @ np.kron(eye(4),b.T)
        close(c, np.kron(eye(4),g) @ C[:32,:32])

for o,o2 in permutations(orders,2):
    mu,nu = o[0],o2[0]
    successes = 0
    for x in product(range(9),repeat=4):
        first = set(path(x,9,o))
        second = set(path(x,9,o2))
        for h in (1,3):
            if x[mu]//h%3 and x[nu]//h%3:
                successes += 1
                starts = range(x[mu]//(3*h)*3*h,x[mu]//h*h)
                span = [e for e in first if e[1] == mu and e[0][mu] in starts]
                assert len(span) >= h and set(span).isdisjoint(second)
                break
    assert successes == 9**4 - 45**2

# A first success on three disjoint ternary digits and phase exclusion.
counts = Counter(a != 0 and b != 0 and c == 0
                 for a,b,c in product(range(3),repeat=3))
assert counts[True] == 4
for h in (9,27,81):
    for j in range(h//3):
        for z in range(h//3):
            phase = -j
            assert (z-phase) % (9*h) < h
            for shift in range(3,9):
                assert (z + shift*h - phase) % (9*h) >= h
    for t in range(h//9):
        assert h/2 < 2*h//3 - t and 2*h//3 + h//9 < h
print("three tree orders, all six mixed digit tests on 9^4, charge contacts and phase selections OK")
