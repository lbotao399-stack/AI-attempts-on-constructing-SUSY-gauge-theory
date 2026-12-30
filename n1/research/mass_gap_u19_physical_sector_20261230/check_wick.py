"""Independent ordered eight-Majorana Pfaffian check of Wick.lean, with π⁸ removed."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def mul(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def pairings(ids):
    if not ids:
        yield 1, ()
        return
    for j in range(1, len(ids)):
        for sign, tail in pairings(ids[1:j] + ids[j+1:]):
            yield (-1)**(j-1)*sign, ((ids[0], ids[j]),) + tail


def entry(i, j, y):
    # γ_0 and γ_3 in OA running witness (1), times C⁻¹ on the right.
    # The two nonzero entries per chiral block are symmetric in spin.
    x, z = i//2, j//2
    dt, ds = x-z, y[x]-y[z]
    spins = i % 4, j % 4
    if sum(spins) != 3:
        return 0, 0
    r = (dt*dt + ds*ds)**2
    return Q(-dt if 0 in spins else dt, r), Q(ds, r)


def colour_factor(edges):
    # The two legs of each bilinear carry the same adjoint colour.
    return sum(all(c[i//2] == c[j//2] for i, j in edges)
               for c in product(range(3), repeat=4))


# C P_+ has upper entry -1, C P_- has upper entry +1. The 1/2 cancels
# against the two antisymmetric entries at each of the four vertices.
TERMS = [(s*colour_factor(e), e) for s, e in pairings(tuple(range(8)))
         if all(i % 4 + j % 4 == 3 for i, j in e)]


def pfaffian(y):
    real = imag = 0
    for coefficient, edges in TERMS:
        term = (coefficient, 0)
        for i, j in edges:
            term = mul(term, entry(i, j, y))
        real += term[0]
        imag += term[1]
    if imag:
        raise ArithmeticError((y, imag))
    return real


def wick(y):
    a, b, c, d = [y[i] - y[(i + 1) % 4] for i in range(4)]
    p = (1 + a*a)*(1 + c*c)
    q = (1 + b*b)*(9 + d*d)
    tr = (1 + a*b)*(-3 + c*d) - (a-b)*(-d-3*c)
    return Q(9, p**3) + Q(9, q**3), Q(-6*tr, (p*q)**2)


def main():
    grid = [(0,), (1,), (2,), (3,), (0, 1), (0, 2), (0, 3)]
    total = disconnected = connected = 0
    count = 0
    for signs in product((1, -1), repeat=len(grid)):
        y = tuple(sum(1 for s, edge in zip(signs, grid) if s == -1 and j in edge)
                  for j in range(4))
        sign = prod(signs)
        full = pfaffian(y)
        pairs, loop = wick(y)
        if full != pairs + loop:
            raise ArithmeticError((y, full, pairs, loop))
        disconnected += sign*pairs
        connected += sign*loop
        total += sign*full
        count += 1
    if (count, disconnected, connected, total) != (128, 0, Q(-10695463, 63375000), connected):
        raise ArithmeticError((count, disconnected, connected, total))
    print(f"PASS {count} words, pairs {disconnected}, loop {connected}, Pfaffian {total}")


if __name__ == "__main__":
    main()
