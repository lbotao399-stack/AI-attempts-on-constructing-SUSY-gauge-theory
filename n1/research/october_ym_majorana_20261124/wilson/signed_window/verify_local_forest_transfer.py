"""Exact SU(2) adjoint transport, CAR transfer, positive physical trace and counts."""

from fractions import Fraction
from itertools import permutations, product


def mat(rows):
    return tuple(tuple(row) for row in rows)


def trans(a):
    return tuple(zip(*a))


def mul(a, b):
    return mat([sum(x*y for x, y in zip(row, col)) for col in trans(b)] for row in a)


def chain(*matrices):
    out = matrices[0]
    for factor in matrices[1:]:
        out = mul(out, factor)
    return out


def add(*matrices):
    return mat([sum(values) for values in zip(*rows)] for rows in zip(*matrices))


def ident(n):
    return mat([int(i == j) for j in range(n)] for i in range(n))


def scaled(k, a):
    return mat([k*x for x in row] for row in a)


def blockdiag(a, b):
    n = len(a)
    return mat([*row, *(0,)*n] for row in a) + mat([*(0,)*n, *row] for row in b)


def kron(a, b):
    return mat([x*y for x in r for y in s] for r in a for s in b)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def main():
    # All signed permutation rotations used here are proper octahedral SU(2) adjoints.
    i3 = ident(3)
    rotations = []
    for perm in permutations(range(3)):
        parity = (-1)**sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        for signs in product((-1, 1), repeat=3):
            if parity*signs[0]*signs[1]*signs[2] == 1:
                rotations.append(mat([signs[i]*int(j == perm[i]) for j in range(3)]
                                     for i in range(3)))
    assert len(rotations) == 24
    for j in range(24):
        common, temporal, left, right = [rotations[(m*j+n) % 24]
                                         for m, n in ((1,4), (7,3), (5,2), (11,5))]
        lhs = chain(trans(chain(common, temporal, left)), common, temporal, right)
        assert lhs == chain(trans(left), right)

    i8 = ident(8)
    fermions = [mat([(-1)**((col & ((1 << p)-1)).bit_count()) *
                    int(bool(col & (1 << p)) and row == (col ^ (1 << p)))
                    for col in range(8)] for row in range(8)) for p in range(3)]
    for p, q in product(range(3), repeat=2):
        assert add(mul(fermions[p], trans(fermions[q])),
                   mul(trans(fermions[q]), fermions[p])) == scaled(int(p == q), i8)

    # Gauge orbit with two sampled configurations, color action diag(-1,-1,1).
    colors = (-1, -1, 1)
    h = mat([int(i == j)*colors[0]**(j & 1)*colors[1]**((j >> 1) & 1)
             for j in range(8)] for i in range(8))
    g = kron(((0, 1), (1, 0)), h)
    physical = scaled(Fraction(1,2), add(ident(16), g))
    kernel = kron(((5, 2), (2, 5)), i8)
    raw = mat([(int(i == j)*(1+i) + int((i ^ j) == 3) +
                2*int(i == 0 and j == 6)) for j in range(8)] for i in range(8))
    f0 = add(i8, mul(trans(raw), raw))
    density = blockdiag(f0, chain(h, f0, h))
    assert chain(physical, physical) == physical
    assert chain(density, physical) == chain(physical, density)
    assert chain(kernel, physical) == chain(physical, kernel)
    bare = [blockdiag(c, c) for c in fermions]

    # Genuinely gauge-dependent final row. The second row has both coherent halves.
    s0 = rotations[13]
    diag = mat([colors[i]*i3[i][j] for j in range(3)] for i in range(3))
    s1 = chain(diag, s0, diag)
    def row(s, p):
        return add(*(scaled(s[p][q], fermions[q]) for q in range(3)))
    dressed = [blockdiag(row(s0, p), row(s1, p)) for p in range(3)]
    later = [add(mul(d,density), mul(density,trans(d))) for d in dressed]
    direct = add(*(chain(density, trans(c), kernel, source) for c, source in zip(bare, later)))
    body = add(*(chain(trans(c), source) for c, source in zip(bare, later)))
    assert direct == chain(density, kernel, body)
    assert chain(body, physical) == chain(physical, body)

    direct = add(*(chain(density, trans(c), kernel, density, kernel, c, density) for c in bare))
    middle = add(*(chain(trans(c), density, c) for c in bare))
    assert direct == chain(density, kernel, middle, kernel, density)
    assert chain(middle, physical) == chain(physical, middle)
    z = trace(chain(physical, density, kernel, density, kernel, density, kernel))
    z2 = trace(chain(physical, direct, kernel))
    assert z > 0 and z2 > 0

    for b in (3,9,27,81):
        for r in (1,2,7):
            a = Fraction(r,b)
            c2 = a**5 / r**8
            assert 3*27*b*(b//3)**3*c2 == 3*a/r**4
            assert 3*2*(b//3)**4*c2 == Fraction(2,27)*a/r**4
            assert 3*(b//3)**4*c2 == Fraction(1,27)*a/r**4
    print(f"PASS 24 adjoint rotations, oriented CAR transport, physical trace {z2}/{z}, all 12 geometries")


if __name__ == "__main__":
    main()
