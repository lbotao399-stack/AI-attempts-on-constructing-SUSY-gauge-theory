"""Checks for Selected lifts. Exact two-index changes and a third-order control."""

from fractions import Fraction as Q
from itertools import product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mul(row, mat):
    return tuple(dot(row, c) for c in zip(*mat, strict=True))


def total(rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def transport(cut, levels):
    # W_s with low rank one and complement rank one, arbitrary low mixing.
    w = [[(Q(1), Q(0))]] + [[] for _ in range(levels)]
    steps = []
    for s in range(levels):
        a = Q(1, 3**cut)
        u = Q(1, 3**(cut+1))
        steps.append([((a, 0), (a*(1+s), u)), ((2-s, 3), (5, 7)), ((1, s-1), (0, 2))])
        w[s+1].append(mul(w[s][0], steps[s][0]))
    for r in (1, 2):
        forces = [total(mul(w[s][r-k], steps[s][k]) for k in range(1, r+1))
                  for s in range(levels)]
        z = [Q(0)]
        for f in forces:
            z.append(z[-1]*u+f[1])
        w[-1].append((Q(0), z[-1]))
        for s in reversed(range(levels)):
            x = (w[s+1][r][0]-forces[s][0]-steps[s][0][1][0]*z[s])/a
            w[s].append((x, z[s]))
            assert total(mul(w[s][r-k], steps[s][k]) for k in range(r+1)) == w[s+1][r]
    # At j, eliminate the measured coordinates. Carry the entire residual
    # down, with no new projection on any intermediate low mode.
    f = [(Q(0), Q(1))]+[(-w[-1][k][1]/w[-1][0][0], Q(0)) for k in (1, 2)]
    hits = 0
    for s in reversed(range(levels+1)):
        for r in range(3):
            assert sum(dot(w[s][k], f[r-k]) for k in range(r+1)) == 0
        if s == 0:
            break
        f = [total(tuple(dot(row, f[r-k]) for row in steps[s-1][k])
                   for k in range(max(0, r+1-len(f)), min(r, 2)+1))
             for r in range(len(f)+2)]
        hits += bool(f[3][0])
    return hits


def selection():
    checks = 0
    for k, l, b, c, h in product(range(4), repeat=5):
        if k+l > 3 or h > l or h+b+c > 3:
            continue
        assert k+b+l-h+c <= 6-2*h
        checks += 1
    return checks


if __name__ == "__main__":
    hits = sum(transport(n, k) for n, k in product(range(9), range(1, 10)))
    assert hits > 300
    print("Selected lifts:", hits, "nonzero third-size controls,", selection(), "selections")
