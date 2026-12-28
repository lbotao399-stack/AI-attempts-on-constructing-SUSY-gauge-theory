"""Finite checks for overlap_spin_rank_dec27.md.

Issue 305. Operator Li Botao. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
These are algebra and mesh checks. The analytic estimates use the cited inputs.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def rank(rows):
    reduced = [list(map(Q, row)) for row in rows]
    r = 0
    for c in range(len(reduced[0])):
        i = next((k for k in range(r, len(rows)) if reduced[k][c]), None)
        if i is None:
            continue
        reduced[i], reduced[r] = reduced[r], reduced[i]
        for k in range(r + 1, len(rows)):
            v = reduced[k][c] / reduced[r][c]
            reduced[k] = [a-v*b for a, b in zip(reduced[k], reduced[r])]
        r += 1
    return r


def pfaffian(m, order):
    if not order:
        return 1
    return sum((-1)**(a+1)*m[order[0]][j]*pfaffian(m, order[1:a]+order[a+1:])
               for a, j in enumerate(order[1:], start=1) if m[order[0]][j])


def rank_and_signs():
    # Work per color. Pick nonsymmetric spin matrices on the separated line.
    rng = Random(3052716)
    pairs = list(combinations(range(4), 2))
    cases = 0
    for _ in range(8):
        while True:
            a = [[rng.randrange(-7, 8) for _ in range(4)] for _ in range(4)]
            c = [[a[i][j]-a[j][i] for j in range(4)] for i in range(4)]
            s = [[rng.randrange(-7, 8) for _ in range(4)] for _ in range(4)]
            if rank(s) == rank(c) == 4:
                break

        def bil(i, j, k, l):
            return s[i][l]*s[j][k]-s[i][k]*s[j][l]

        assert rank([[bil(i, j, k, l) for i, j in pairs] for k, l in pairs]) == 6
        rows = []
        for alpha, beta in product(range(4), repeat=2):
            # V(a) for a_{alpha,beta}=1, then A, then B.
            row = []
            for (i, j), (k, l) in product(pairs, repeat=2):
                m = [[0]*6 for _ in range(6)]
                for x, b in enumerate([beta, None, i, j]):
                    if x == 1:
                        continue
                    for y, d in [(4, k), (5, l)]:
                        m[x][y] = s[b][d]
                for z, b in [(2, i), (3, j)]:
                    m[1][z] = -2*c[alpha][b]
                for x, y in combinations(range(6), 2):
                    m[y][x] = -m[x][y]
                value = pfaffian(m, list(range(6)))
                expect = 2*c[i][alpha]*bil(beta, j, k, l)
                expect += 2*c[j][alpha]*bil(i, beta, k, l)
                assert value == expect
                row.append(value)
                cases += 1
            rows.append(row)
        assert rank(rows) == 16
    return cases


def shifted_line():
    # Keep the near array completely arbitrary, including its value at zero.
    rng = Random(305)
    cases = 0
    for n in [13, 17, 29]:
        u = [rng.randrange(-100, 101) for _ in range(n)]
        f = [rng.randrange(-10, 11) for _ in range(n)]
        w = [rng.randrange(-10, 11) for _ in range(n)]
        for delta, xi, eta in product(range(-3, 4), repeat=3):
            h = sum(f[(x+delta) % n]*u[(x+xi) % n]*w[(x+eta) % n]
                    for x in range(n))
            k = sum(f[(x+delta-xi) % n]*u[x]*w[(x+eta-xi) % n]
                    for x in range(n))
            assert h == k
            # Affine Taylor inputs give the two first moments of (7).
            df, dw = rng.randrange(-5, 6), rng.randrange(-5, 6)
            e = Q(1, n)
            direct = sum((f[x]+e*(delta-xi)*df)*(w[x]+e*(eta-xi)*dw)*u[x]
                         for x in range(n))
            c0 = sum(f[x]*w[x]*u[x] for x in range(n))
            c1 = sum(((delta-xi)*df*w[x]+(eta-xi)*dw*f[x])*u[x] for x in range(n))
            assert direct-c0-e*c1 == e**2*(delta-xi)*(eta-xi)*df*dw*sum(u)
            cases += 1
    return cases


def connected_three():
    rng = Random(20261227)
    for _ in range(128):
        c1, c2, c3, c12, c13, c23, c123 = (rng.randrange(-9, 10) for _ in range(7))
        c1 += rng.randrange(-10**8, 10**8)  # arbitrary one-label scalar
        m12, m13, m23 = c12+c1*c2, c13+c1*c3, c23+c2*c3
        m123 = c123+c12*c3+c13*c2+c23*c1+c1*c2*c3
        assert m123-c1*m23-c2*m13-c3*m12+2*c1*c2*c3 == c123
    return 128


if __name__ == "__main__":
    print("Pfaffian entries", rank_and_signs(), "with eight rank-16 maps")
    print("Shift and Taylor identities", shifted_line())
    print("Connected subtractions", connected_three())
