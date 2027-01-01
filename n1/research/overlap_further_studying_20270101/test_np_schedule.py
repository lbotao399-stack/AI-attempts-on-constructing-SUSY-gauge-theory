"""Compare grouped and direct histories on a momentum plane of the 4D gauge law.

The two transverse zero momenta force all their nonprincipal aliases
to vanish. Both calculations use the normalized four-dimensional filter.
"""

from math import pi, sin, prod
from functools import lru_cache
from itertools import product


def box(L, p):
    return sin(L*p/2)/(L*sin(p/2)) if p else 1.


def delta(p):
    return sum(4*sin(x/2)**2 for x in p)


def aliases(L, p):
    for i, j in product(range(-(L//2), L//2+1), repeat=2):
        yield ((p[0]+2*pi*i)/L, (p[1]+2*pi*j)/L, 0., 0.)


def common(L, p):
    return box(L, p[0])*box(L, p[1])


@lru_cache(None)
def grouped(p, steps, k=1.7):
    if not steps:
        return [1/delta(p)]*4
    L, a = steps[0]
    out = [1/k]*4
    for z in aliases(L, p):
        G = grouped(z, steps[1:], k)
        h = common(L, z)**(2*a)/L**2
        for i in range(4):
            out[i] += h*G[i]*box(L, z[i])**2
    return out


def expanded(p, steps, k=1.7):
    G = [0.]*4
    for n in range(len(steps)+1):
        M = prod(L for L, _ in steps[:n])
        for z in aliases(M, p):
            h = common(M, z)**steps[0][1] if n else 1.
            W = M
            for j in range(1, n):
                W //= steps[j-1][0]
                h *= common(W, z)**(steps[j][1]-steps[j-1][1])
            u = h*h/(M*M*(delta(z) if n == len(steps) else k))
            for i in range(4):
                G[i] += u*box(M, z[i])**2
    return G


def distance(x, y):
    return max(abs(a-b) for a, b in zip(x, y))


if __name__ == "__main__":
    schedule = ((3, 6), (3, 7), (5, 8), (3, 8))
    for p in ((0.3, 0.5, 0., 0.), (2.7, -0.4, 0., 0.), (-1.5, 1., 0., 0.)):
        other = ((3, 6), (3, 6), (5, 6), (3, 6))
        wrong = distance(grouped(p, schedule), grouped(p, other))
        assert wrong > 1e-7
        d = []
        for n in range(5):
            layers = schedule[:n]
            G = grouped(p, layers)
            assert distance(G, expanded(p, layers)) < 1e-11
            assert abs(G[2]-G[3]) < 1e-13
            if n:
                L, a = layers[-1]
                alternate = layers+((3, a+1),)
                near = grouped(p, alternate)
                assert distance(near, expanded(p, alternate)) < 1e-11
                d.append(distance(G, near))
        assert all(x > y for x, y in zip(d, d[1:]))
    print("27 variable-width comparisons and 3 frozen-index controls passed")
