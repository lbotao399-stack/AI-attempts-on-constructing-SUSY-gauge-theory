"""Check the spin basis, finite separation and reflected words independently."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import lcm, prod
import runpy
from pathlib import Path

axis = runpy.run_path(str(Path(__file__).with_name("check_wick.py")))
require, pairs = axis["require"], axis["pairs"]


def matrix(f):
    return tuple(tuple(f(i, j) for j in range(4)) for i in range(4))


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in range(4)))


def check_basis():
    # Integer real and imaginary parts of magnitude < 32, exactly representable.
    sigma = (((1, 0), (0, 1)), ((0, 1), (1, 0)),
             ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))
    gam = tuple(matrix(lambda i, j:
                       0 if i//2 == j//2 else sigma[k][i % 2][j % 2] *
                       (1 if not k else (1j if i < 2 else -1j)))
                for k in range(4))
    charge = matrix(lambda i, j: (0 if i//2 != j//2 else
                                  (-1 if i < 2 else 1)*axis["J"][i % 2][j % 2]))
    inv = matrix(lambda i, j: -charge[i][j])
    require(mul(charge, inv) == matrix(lambda i, j: int(i == j)), "inverse")
    chirality = mul(mul(gam[0], gam[1]), mul(gam[2], gam[3]))
    require(chirality == matrix(lambda i, j: (1 if i < 2 else -1)*int(i == j)), "chirality")
    for a, b in product(range(4), repeat=2):
        ab, ba = mul(gam[a], gam[b]), mul(gam[b], gam[a])
        require(matrix(lambda i, j: ab[i][j] + ba[i][j]) ==
                matrix(lambda i, j: 2*int(i == j and a == b)), "Clifford")
    for k in range(4):
        spin = mul(gam[k], inv)
        for i, j in product(range(4), repeat=2):
            require(gam[k][i][j] == gam[k][j][i].conjugate(), "Hermitian")
            require(spin[i][j] == spin[j][i], "symmetric")
            u, v = i % 2, j % 2
            expect = ((-1 if i < 2 else 1)*axis["J"][u][v],
                      (1j if not u else -1j)*int(u == v), int(u == v), -1j*int(u != v))
            require(spin[i][j] == (0 if i//2 == j//2 else expect[k]), (k, i, j))
    # U01 places time in slot 3. Read y via physical(y), which
    # reverses each spatial coordinate before the U01 contraction.
    u01 = tuple(matrix(lambda i, j: -gam[m][i][j]) for m in (1, 2, 3)) + (gam[0],)
    require(u01[1] == ((0, 0, 0, -1), (0, 0, 1, 0),
                       (0, 1, 0, 0), (-1, 0, 0, 0)), "displaced axis")
    theta = mul(charge, u01[3])
    tr = matrix(lambda i, j: theta[j][i])
    for pos in (0, 1):
        block = matrix(lambda i, j: charge[i][j] * int(j//2 == pos))
        other = matrix(lambda i, j: charge[i][j] * int(j//2 != pos))
        require(mul(tr, mul(block, theta)) == matrix(lambda i, j: -other[i][j]),
                "reflection of chiral projector")
    print("PASS Clifford basis, chirality, inverse C, 64 spin entries and reflection")


def determinant(rows):
    """Integer fraction-free elimination after clearing one denominator per row."""
    if not rows:
        return Q(1)
    n = len(rows)
    l = [lcm(*(q.denominator for q in row)) for row in rows]
    a = [[v.numerator*(m//v.denominator) for v in row] for row, m in zip(rows, l)]
    sign, previous = 1, 1
    for i in range(n - 1):
        row = next((r for r in range(i, n) if a[r][i]), None)
        if row is None:
            return Q(0)
        if row != i:
            a[i], a[row] = a[row], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                v, r = divmod(pivot*a[j][k] - a[i][k]*a[j][i], previous)
                require(r == 0, "fraction-free division")
                a[j][k] = v
        previous = pivot
    return Q(sign*a[-1][-1], prod(l))


def subsets(m):
    p = m
    while p:
        yield p
        p = (p-1) & m
    yield 0


def read(radius):
    # Bit i is a vertex on the positive half and bit i+4 its reflected copy.
    @lru_cache(None)
    def element(i, m, a, j, w, b):
        t = (1 if i < 4 else -1)*(radius + i % 4) - (1 if j < 4 else -1)*(radius + j % 4)
        x = radius*((1 + i % 4)*m - (1 + j % 4)*w)
        return Q(-t*axis["J"][a][b] + x*int(a == b), (t*t+x*x)**2)

    @lru_cache(None)
    def single(mask):
        vertices = [i for i in range(8) if (mask >> i) & 1]
        plus = [i for i in vertices if (i % 2 == 0) == (i < 4)]
        minus = [i for i in vertices if i not in plus]
        if len(plus) != len(minus):
            return Q(0)
        # Grouping complete pairs costs no sign. The block Pfaffian sign
        # cancels the sign of the positive-chirality bilinears.
        answer = Q(0)
        for flags in product((0, 1), repeat=len(vertices)):
            d = dict(zip(vertices, flags))
            a = [[element(i, d[i], s, j, d[j], t) for j in minus for t in (0, 1)]
                 for i in plus for s in (0, 1)]
            answer += (-1)**sum(flags)*determinant(a)
        return answer

    @lru_cache(None)
    def colours(mask, count=3):
        if count == 1:
            return single(mask)
        return sum((single(p)*colours(mask ^ p, count - 1) for p in subsets(mask)), Q(0))

    masks = [15, *(2**i + 2**j for i, j in pairs)]
    direct = [colours(m) for m in masks]
    reflected = [colours(m | m << 4) for m in masks]
    for j, (i, k) in enumerate(pairs, 1):
        expected = sum(((-1)**(a+b) * Q(3, ((i-k)**2 + radius**2 *
                        ((1+i)*a - (1+k)*b)**2)**3)
                        for a, b in product((0, 1), repeat=2)), Q(0))
        require(direct[j] == (expected if (i+k) % 2 else 0), "free two-point formula")
    return direct, reflected


def main():
    check_basis()
    values = [Q(748, 81), 3, 3, 0, 0, Q(1, 243), 3]
    prev = None
    print("R   largest first error   largest square error   largest variance bound")
    for r in (1, 2, 4, 8, 16, 32):
        direct, reflected = read(r)
        loss = [y-x*x for x, y in zip(direct, reflected)]
        require(min(loss) >= 0, (r, "positivity"))
        first = max(abs(x-z) for x, z in zip(direct, values))
        second = max(abs(y-z*z) for y, z in zip(reflected, values))
        total = max(y - 2*x*z + z*z for x, y, z in zip(direct, reflected, values))
        current = first, second, total
        require(all(t > 0 for t in current), (r, "nontrivial"))
        if prev and r >= 4:
            require(all(t < s for s, t in zip(prev, current)), (r, "sample trend"))
        print(f"{r:2d}  " + "            ".join(f"{float(t):.6e}" for t in current))
        prev = current
    require(max(prev) < Q(1, 10**6), "last grid")
    print("PASS 42 exact first and 42 reflected words, up to sixteen fermion legs")


if __name__ == "__main__":
    main()
