"""Issue 305. Exact finite checks for overlap_finite_marks_dec22.md.

OpenAI Codex GPT-6, human operator Li Botao. Standard library only.
These finite tests do not establish the angular estimate, its limit,
or the remaining physical vacuum comparison.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

checks = Counter()


def require(name, result):
    if not result:
        raise AssertionError(name)
    checks[name] += 1


def factor(v, x):
    """x is the square of the comparison mass."""
    y = x * (1 - v)
    return (v + y) ** 3 * (v + 3 * y) / (v + 2 * y) ** 3


def probabilities(v, x):
    y = x * (1 - v)
    u = y / (v + y)
    return u**3 * (2 + u) / (1 + 2 * u)


def scalar():
    for x in (F(1, 3), F(1, 5), F(1, 29), F(1, 2**30)):
        previous = F(1)
        for j in range(257):
            v = F(j, 256)
            y = x * (1 - v)
            g = factor(v, x)
            q = probabilities(v, x)
            require("sharp comparison", max(v, 3 * (v + y) / 8) <= g <= v + 3 * y / 8)
            require("increment", g - v == y**3 * (2 * v + 3 * y) / (v + 2 * y) ** 3)
            require("mark probability", q == 1 - v / g and 0 <= q <= previous)
            previous = q
            require("scaled increment", g - v >= 9 * (factor(v, x / 9) - v))
            require("trace payment", (x / (v + x)) ** 3 <= 8 * (q + x**3))
            w = x / (1 - x)
            require("resolvent identity", (w / (v + w) - x) / (1 - x) == y / (v + y))
            derivative = (
                (4 * v * y + 9 * y**2) * (v + 2 * y)
                - 6 * y**2 * (2 * v + 3 * y)
            )
            require("increment derivative", derivative == v * y * (4 * v + 5 * y))


def expansion(values, x):
    coeffs = [F(1)]
    for v in values:
        inc = factor(v, x) - v
        coeffs = [v * a + inc * b for a, b in zip(coeffs + [0], [0] + coeffs)]
    return coeffs


def truncated():
    # Exact zeros include both saturated and oversaturated source ranks.
    vals = (F(0), F(1, 1000000), F(1, 300), F(1, 64), F(1, 3), F(1))
    for n in range(2, 8):
        x, small = F(1, 8), F(1, 72)
        for values in combinations_with_replacement(vals, n):
            large_coeff, small_coeff = expansion(values, x), expansion(values, small)
            g = prod(factor(v, small) for v in values)
            count = sum(probabilities(v, small) for v in values)
            require("full expansion", sum(small_coeff) == g)
            require("expected count", sum(j * a for j, a in enumerate(small_coeff)) == count * g)
            for s in range(2, n + 1):
                h = sum(large_coeff[: s + 1])
                hsmall = sum(small_coeff[: s + 1])
                require("truncation", prod(values) <= hsmall <= h <= sum(large_coeff))
                if count <= s - F(1, 8):
                    require("small count", (s + 1 - count) * g <= (s + 1) * hsmall)
                if count >= s - F(1, 2):
                    for d in range(1, s):
                        base = prod(factor(v, x) for v in values[:d]) * prod(values[d:])
                        k = s - d
                        price = prod(F(2 * j - 1, 2) for j in range(1, k + 1)) / factorial(k)
                        require("large count", h >= base * (x / small) ** k * price)
                        if not base:
                            require("oversaturation", values[d] == 0)
                        elif not values[0]:
                            require("exact saturation", h > 0 and prod(values) == 0)


def pfaffian(matrix):
    if not matrix:
        return F(1)
    total = F(0)
    for j in range(1, len(matrix)):
        if matrix[0][j]:
            minor = [[val for k, val in enumerate(row) if k not in (0, j)]
                     for i, row in enumerate(matrix) if i not in (0, j)]
            total += (-1)**(j + 1) * matrix[0][j] * pfaffian(minor)
    return total


def skew_test():
    # Two real normal overlap-circle blocks. The charge is diag(J,-J)
    # in each block. Its Pfaffian on the two blocks together is +1.
    # At zero allow either a neutral kernel or four zero slots of one chirality.
    for slope1, slope2 in product((None, 0, 1, 2, 7), repeat=2):
        for amplitudes in ((F(3, 5), F(4, 5)), (F(0), F(1))):
            for chiral in (False, True):
                vals = []
                matrix = [[F(0)] * 8 for _ in range(8)]
                for block, slope in enumerate((slope1, slope2)):
                    v = F(0) if slope is None else F(1, 1 + slope**2)
                    vals.append(v)
                    a = (slope or 0) * v
                    for i, j, e in ((0, 1, v), (2, 3, -v), (0, 3, a), (1, 2, -a)):
                        i, j = i + 4 * block, j + 4 * block
                        matrix[i][j], matrix[j][i] = e, -e
                require("vacuum", pfaffian(matrix) == prod(vals))
                rows = [[amplitudes[j // 4] * (j % 4 == i)
                         * (not chiral or vals[j // 4] != 0 or i < 2)
                         for j in range(8)] for i in range(4)]
                # In the chiral case use the actual projected rows of the
                # allowed chirality only on four equal-chirality zero slots.
                # The form there is zero, and no illegal opposite row is used.
                x = F(1, 16)
                g = [factor(v, x) for v in vals]
                cost = sum(a**2 / b for a, b in zip(amplitudes, g))
                base = g[vals.index(min(vals))] * max(vals)
                for l in (1, 2):
                    for sel in combinations(range(4), 2 * l):
                        augmented = [row + [-rows[j][i] for j in sel]
                                     for i, row in enumerate(matrix)]
                        augmented.extend(rows[j] + [F(0)] * (2 * l) for j in sel)
                        word = pfaffian(augmented)
                        # Cauchy on the changed row cost:
                        # (sum w_i / sqrt(g_i))^2 <= sum w_i / g_i.
                        require("two-sided minor", word**2 <= cost**l * base**2)
                if chiral:
                    continue
                # Complete shift on a spin-coherent coisometry, both signs
                # evaluated as polynomials, so the odd part is the first term.
                t = F(2, 9)
                tops = []
                for sign in (1, -1):
                    shifted = [row[:] for row in matrix]
                    for i, j in product(range(8), repeat=2):
                        shifted[i][j] += sign * t * sum(
                            c * (rows[a][i] * rows[b][j] - rows[b][i] * rows[a][j])
                            for a, b, c in ((0, 1, 1), (2, 3, -1))
                        )
                    tops.append(pfaffian(shifted))
                require("top first variation", tops[0] - tops[1] == 4 * t * prod(vals))


def powers():
    r = 12 * 32**4
    s, delta, rho = r // 2, F(1, 16 * r), F(1, 6 * r)
    p = F(1, 3)
    eta = F(2, 9) + 2 * rho / 3
    a = (4 + eta) / (4 + p)
    require("transverse powers", eta < p and a == (38 + 6 * rho) / 39)
    require("translation saving", 4 * (1 - a) == (4 - 24 * rho) / 39)
    # Linear pieces, with both parities for the ceiling in the second entry.
    for l in (*range(1, 11), r // 2 - 1, r // 2):
        low = min(F(l, 6), 1) * 4 * (1 - a) - l * rho
        high = 2 * (rho - delta) * (s - (l + 1) // 2) - l * delta
        require("large-count power", high >= F(1, 48))
        require("word power", min(low, high) > F(1, 60))
        if l >= 2:
            require("top power", min(low, high) > F(1, 53))
        if l == r // 2:
            require("last endpoint", high == F(1, 48) and low == F(1, 52) - F(4, 39 * r))


if __name__ == "__main__":
    scalar()
    truncated()
    skew_test()
    powers()
    for label, count in sorted(checks.items()):
        print(f"{count:6}  {label}")
    print(f"{sum(checks.values())} exact finite checks passed")
