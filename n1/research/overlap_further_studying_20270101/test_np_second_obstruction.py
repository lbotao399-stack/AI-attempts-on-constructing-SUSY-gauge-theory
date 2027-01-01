"""Alternating probes for second-obstruction.md. No charge reconstruction."""
from itertools import combinations, permutations, product
from math import comb

x, y = (1, 0), (0, 1)
xx, xy, yy = (2, 0), (1, 1), (0, 2)
s = (xx, xy, yy)


def bracket(a, b):
    return a[0]*b[1]-a[1]*b[0], (a[0]+b[0]-1, a[1]+b[1]-1)


def pair(a, b):
    return (-1)**a[0]*2//comb(2, a[0]) if a[0]+b[0] == 2 else 0


def sign(p):
    return (-1)**sum(i > j for k, i in enumerate(p) for j in p[k+1:])


def invariant(args, degrees):
    if sorted(map(sum, args)) != list(degrees):
        return 0
    if degrees == (2, 2, 2):
        return sign(args) if len(set(args)) == 3 else 0
    order = sorted(range(3), key=lambda i: sum(args[i]))
    a, b, c = (args[i] for i in order)
    z, e = bracket(a, c)
    return sign(order)*z*pair(e, b)


def differential(args, fn):
    out = 0
    for i, j in combinations(range(len(args)), 2):
        a, b = args[i], args[j]
        z, e = bracket(a, b)
        if z and sum(e):
            out += (-1)**(i+j+1)*z*fn([e]+[u for k, u in enumerate(args) if k not in (i, j)])
    return out


def probes():
    for args, expected in (((x, y, (3, 0), (0, 3)), (36, 0)),
                           ((x, (0, 3), xx, xy), (None, 3))):
        for p in permutations(range(4)):
            for shape, goal in zip(((1, 2, 3), (2, 2, 2)), expected):
                if goal is None:
                    continue
                assert abs(differential([args[i] for i in p], lambda z: invariant(z, shape))) == goal
                assert differential([args[i] for i in p], lambda z: invariant(z, shape)) == (
                    sign(p)*differential(args, lambda z: invariant(z, shape)))


def trace():
    for a, b in product((x, y), repeat=2):
        def f(c, d):
            return int((a, b) == (c, d))

        for h in s:
            def action(c, d):
                u, v = bracket(h, c)
                r, t = bracket(h, d)
                return u*f(v, d)+r*f(c, t)
            assert action(x, y)-action(y, x) == 0
    for a, b in combinations(s, 2):
        def alt(args):
            return int(tuple(args) == (a, b))-int(tuple(args) == (b, a))
        for args in permutations(s):
            assert differential(args, alt) == 0


if __name__ == "__main__":
    probes()
    trace()
    print("Constant and gradient probes: all permutations and all coefficient tensors passed")
