"""Finite Ward identities and a four-seam zero-mode contact. No external modules."""
from itertools import permutations, product
from fractions import Fraction as F
from math import prod


def wedge(i, j):
    if i & j:
        return 0
    return (-1)**sum((i >> (k + 1)).bit_count()
                     for k in range(j.bit_length()) if j >> k & 1)


def check_density():
    # Internal generators first. Compare against every complementary word.
    m, n = 4, 6
    top = (1 << n) - 1
    for u in range(1 << n):
        j = (u & 15).bit_count()
        if u.bit_count() % 2 != 1 or j == m:
            continue
        for w in range(1 << n):
            result = 0
            for r in range(m):
                b = 1 << r
                if b & w and (u | b | w) == top:
                    dh = wedge(b, w ^ b)
                    result -= F(wedge(b, u) * dh * wedge(u | b, w ^ b), m - j)
            assert result == (wedge(u, w) if u | w == top else 0)
    # Degree m, group part: a fundamental matrix element, Casimir 3/4
    for i, j in product(range(2), repeat=2):
        assert sum(sum(q[i][k]*q[k][j] for k in range(2))
                   for q in quaternion_units[:3]) == -3 * (i == j)


quaternion_units = [
    ((0, 1j), (1j, 0)), ((0, 1), (-1, 0)),
    ((1j, 0), (0, -1j)), ((1, 0), (0, 1))
]


def check_spin():
    # Twice B from the two ordered spinor choices on the negative block.
    for i, j in product(range(4), repeat=2):
        u, v = quaternion_units[i], quaternion_units[j]
        a = [[u[k][1]*v[l][0] - u[k][0]*v[l][1]
              for l in range(2)] for k in range(2)]
        for k, l in product(range(2), repeat=2):
            assert sum(a[k][r]*a[l][r].conjugate() for r in range(2)) == (k == l)
            if i == j:
                assert a[k][l] == k-l
        assert a[0][1]-a[1][0] == -2*(i == j)


def shifted(x, mu, s):
    return tuple(a + s*(k == mu) for k, a in enumerate(x))


def contact(n):
    # In the lifted flat frame the two charged zero-mode colors are
    # constant. The two spin profiles have four antiperiodic continuations.
    def delta(x):
        if any(y % n for y in x):
            return 0
        return (-1)**sum(y//n for y in x)

    coeff = 0
    for x in product(range(n), repeat=4):
        for mu in range(4):
            d = F(delta(shifted(x, mu, 1)) - delta(shifted(x, mu, -1)), 2)
            if not d:
                continue
            for sig in range(4):
                if mu == sig:
                    continue
                # Enumerate the four positive clovers. Do not combine sides
                # or assume the neighbor occurs on just one oriented loop.
                steps = [(mu, 1), (sig, 1), (mu, -1), (sig, -1)]
                for start in range(4):
                    # The four loops start with cyclic permutations.
                    path = steps[start:]+steps[:start]
                    z = x
                    for axis, s in path:
                        t = shifted(z, axis, s)
                        # Link tangent g^2/2 at either endpoint. The clover
                        # contributes 1/4, and the spin wedge gives -1
                        # for axis sig and 0 for axis mu.
                        if axis == sig:
                            coeff -= d*s*F(delta(z)+delta(t), 8)
                        z = t
                    assert z == x
    return coeff


def check_flat():
    for n, expected in [(2, -6), (4, -3), (6, -3)]:
        c = contact(n)
        assert c == expected
        # Eight-mode top word in spin-major color-minor order.
        plus = [(5, -1), (10, -1)]
        minus = [(80, 1), (160, 1)]
        answer = 0
        for factors in product(minus, plus, plus, minus):
            word, value = 0, c
            for pair, sign in factors:
                value *= wedge(word, pair) * sign
                word |= pair
            if word == 255:
                answer += value
        assert answer == 4*expected
        print(f"L={n}  contact / g^2 = {c} M_minus, saturated numerator "
              f"= {answer} g^2 p_red / volume^4")


def det(a):
    return sum(prod(wedge(1 << p[i], 1 << p[j])
                    for i in range(len(p)) for j in range(i+1, len(p)))
               * prod(a[i][p[i]] for i in range(len(p)))
               for p in permutations(range(len(a))))


def check_cofactors():
    # Ordinary columns 0,1 and one flux column 2. No sector weights
    # identify +1 with -1. Independent evaluation and tag extraction.
    by_sector = {0: [[2, 1, 3], [1, 2, 2]], -1: [[3, 2, 2], [-1, 1, 1]],
                 1: [[0, 1, 1], [1, 1, 1]], -2: [[1, 2, 4], [0, 1, -1]]}

    def tag(k, l, i, j):
        return det([[by_sector[k][r][i], by_sector[l][r][j]] for r in range(2)])

    def components(i, j):
        zero = tag(0, 0, i, j)
        unit = tag(-1, 0, i, j)+tag(0, -1, i, j)
        all_terms = sum(tag(k, l, i, j) for k, l in product(by_sector, repeat=2))
        assert all_terms == det([[sum(a[r][q] for a in by_sector.values())
                                  for q in (i, j)] for r in range(2)])
        return zero, unit, all_terms

    d, du, df = components(0, 1)
    assert d*df
    q0 = [F(components(i, j)[0], d) for i, j in [(2, 1), (0, 2)]]
    u = [(components(i, j)[1]-du*q)/d for q, (i, j) in zip(q0, [(2, 1), (0, 2)])]
    for r in range(2):
        assert sum(by_sector[0][r][i]*u[i]+by_sector[-1][r][i]*q0[i]
                   for i in range(2)) == by_sector[-1][r][2]
    assert tag(1, -2, 2, 1)+tag(-2, 1, 2, 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_density()
    check_spin()
    check_flat()
    check_cofactors()
    print("Ward checks passed")
