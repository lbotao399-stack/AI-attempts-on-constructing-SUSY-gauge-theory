"""Exact finite checks for the marked Wilson path and Ward estimates."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

checks = Counter()


def verify(label, condition):
    if not condition:
        raise ArithmeticError(label)
    checks[label] += 1


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def matrix_product(a, b):
    return [[dot(row, column) for column in zip(*b, strict=True)] for row in a]


def matrix_power(a, n):
    m = len(a)
    power = [[int(i == j) for j in range(m)] for i in range(m)]
    while n:
        if n & 1:
            power = matrix_product(power, a)
        a = matrix_product(a, a)
        n //= 2
    return power


def positive_tests():
    # The matrix T is diagonal with eigenvalues t_i = v_i^2.
    for n, k in product(range(3, 40), range(1, 5)):
        h, b = divmod(n, 2)
        v = [1, k, 4]
        t = [x**2 for x in v]
        test = [[int(i == j) + (i + 1) * (j + 1) for j in range(3)] for i in range(3)]
        marked = [[v[i] * test[i][j] * v[j] for j in range(3)] for i in range(3)]
        power = matrix_power(marked, h)
        z = sum(x**n for x in t)
        trace = sum(t[i] ** b * power[i][i] for i in range(3))
        diagonal = sum(t[i] ** b * marked[i][i] ** h for i in range(3))
        linear = sum(t[i] ** (n - 1) * test[i][i] for i in range(3))
        verify(
            "two Jensen steps",
            trace >= diagonal and diagonal * z ** (h - 1) >= linear**h,
        )
        verify(
            "even and odd clocks",
            diagonal == sum(t[i] ** n * F(test[i][i], t[i]) ** h for i in range(3)),
        )
        verify("Markov norm", F(1, n) ** (2 * n) == F(1, n ** (2 * n)))
        verify("rare state", F(1, n) < 1 and n <= 2 ** (2 * n))
        verify("time exponents", 2 * F(n - 1, 2 * n) + F(1, n) == 1)


def translation_tests():
    for n in range(3, 33):
        for length in range(1, n + 1):
            full = n**2 * (n // length)
            verify("full packing", 2 * full * length >= n**3)
            for side in {1, n, n // 2, min(n, 3)}:
                classes = []
                for y in range(side):
                    bonds = {(y + j) % n for j in range(length)}
                    for used, members in classes:
                        if used.isdisjoint(bonds):
                            used.update(bonds)
                            members.append(y)
                            break
                    else:
                        classes.append((bonds, [y]))
                verify("conflict colors", len(classes) <= 2 * length)
                verify(
                    "all translates",
                    sum(len(z) * side**2 for _, z in classes) == side**3,
                )
                for used, group in classes:
                    verify("selected disjoint bonds", len(used) == len(group) * length)
            for k in range(-length, length + 1):
                if 2 * abs(k) >= length:
                    continue
                for step in [-2, -1, 1, 2]:
                    verify("no low-low frequency", 2 * abs(k + step * length) >= length)
    for s in range(1, 9):
        x = F(2, 7)
        verify(
            "observed subsets",
            sum(x ** sum(mask) for mask in product((0, 1), repeat=s) if any(mask))
            == (1 + x) ** s - 1,
        )
    for j in range(1, 15):
        n, b = 36 * 3 ** (6 * j), 3 ** (5 * j)
        verify("physical cube count", F(n**2, b**3) == 36**2 * F(1, 3 ** (3 * j)))


def function(r, n, v):
    # r = exp(E). This test uses rational r, integral v and full thermal weights.
    return r ** (n - v) / (1 + r**n)


def determinants(gram):
    x, y, z = gram[0]
    a, b, c = gram[1]
    d, e, f = gram[2]
    return (
        x,
        x * b - a * y,
        x * (b * f - c * e) - y * (a * f - c * d) + z * (a * e - b * d),
    )


def ward_tests(n, seed):
    t = n // 3
    ratios = [F(2, 3), F(3, 4), F(1), F(1), F(4, 3), F(3, 2)]
    count = len(ratios)
    x = [(r - 1 / r) / 2 for r in ratios]
    energy = [function(r, n, t) for r in ratios]
    reflected = [function(1 / r, n, t) for r in ratios]
    full = [[1, j - 2, seed + j] for j in range(count)]
    electric = [[2 * j, 3 - seed, 1] for j in range(count)]
    full[seed % count] = [0, 0, 0]
    mu = [dot(row, row) for row in full]
    cross = [dot(a, b) for a, b in zip(full, electric, strict=True)]
    total = [[F(0) for _ in range(3)] for _ in range(3)]
    near = [[F(0) for _ in range(3)] for _ in range(3)]
    far = [[F(0) for _ in range(3)] for _ in range(3)]
    for i, j in product(range(count), repeat=2):
        r, s = ratios[i], ratios[j]
        xx, yy = x[i], x[j]
        k = energy[i] * reflected[j] - reflected[i] * energy[j]
        if xx == yy:
            h2 = n * (n - 2 * t) * energy[i] * reflected[j] * 2 / (r + 1 / r)
            verify("equal energies", k == 0 and h2 > 0)
        else:
            h2 = n * k / (xx - yy)
            verify("strict positive ratio", h2 > 0)
            verify(
                "time reversal",
                (energy[i] * reflected[j]) / (reflected[i] * energy[j])
                == (r / s) ** (n - 2 * t),
            )
        verify(
            "tanh majorant",
            6 * h2 <= n**2 * (energy[i] * reflected[j] + reflected[i] * energy[j]),
        )
        if n % 6 == 0:
            q = n // 6
            scale = function(r, n, n // 2) * function(s, n, n // 2)
            if xx == yy:
                divisor = F(4 * q, 1) / (r + 1 / r)
            else:
                divisor = ((r / s) ** q - (s / r) ** q) / (xx - yy)
            verify("hyperbolic mask", h2 == n * scale * divisor)
            for a in (r, s):
                unscaled = a ** (n // 2 - q) + a ** (n // 2 + q)
                verify("two placements", unscaled == a ** (n // 2) * (a**q + a ** (-q)))
            v = n // 6
            for step in (v, -v):
                verify("tilt", function(r, n, t) == r**step * function(r, n, t + step))
        rows = [
            [(xx - yy) * val for val in full[i]],
            [2 * xx * val for val in electric[i]],
            [2 * n * xx * yy * val for val in electric[i]],
        ]
        block = near if (r > 1 > s or s > 1 > r) else far
        for u, v in product(range(3), repeat=2):
            val = h2 * dot(rows[u], rows[v]) * mu[j]
            total[u][v] += val
            block[u][v] += val
        for z in [(2, -3, 1), (1, 1, 0), (-1, 0, 1)]:
            vector = [dot(z, coord) for coord in zip(*rows, strict=True)]
            first = [
                xx * (z[0] * a + 2 * z[1] * b)
                for a, b in zip(full[i], electric[i], strict=True)
            ]
            second = [
                -z[0] * a + 2 * n * z[2] * xx * b
                for a, b in zip(full[i], electric[i], strict=True)
            ]
            verify(
                "affine span",
                vector == [a + yy * b for a, b in zip(first, second, strict=True)],
            )
    fp, fm = dot(mu, energy), dot(mu, reflected)
    rp = dot([a * b for a, b in zip(mu, x, strict=True)], energy)
    rm = -dot([a * b for a, b in zip(mu, x, strict=True)], reflected)
    wp = dot([a * b for a, b in zip(cross, x, strict=True)], energy)
    wm = -dot([a * b for a, b in zip(cross, x, strict=True)], reflected)
    c1, c2, dc1, dc2 = fp - fm, fp + fm, rm - rp, -rp - rm
    tau1, tau2 = -wp - wm, wm - wp
    verify("full Wronskian", total[0][0] == n * (c1 * dc1 - c2 * dc2))
    verify("mixed determinant", total[0][1] == n * (c1 * tau2 - c2 * tau1))
    verify("physical numerator", total[0][2] == n**2 * (dc1 * tau1 - dc2 * tau2))
    verify("three columns", min(determinants(total)) > 0)
    for i, j in product(range(3), repeat=2):
        verify("common projection", near[i][j] + far[i][j] == total[i][j])
        verify("omitted product", far[i][j] ** 2 <= far[i][i] * far[j][j])


def errors():
    for n in range(36, 301, 3):
        eps = F(1, n)
        verify("small denominator", (eps / 2) / eps**2 == F(n, 2))
        for u, v, i, j in product([F(1, 2), -F(1, 3)], [0, 1, -2], [-1, 1], [-1, 1]):
            a, b = u + i * eps, v + j * eps
            verify(
                "ratio difference",
                abs(v / u - b / a) <= 2 * eps * (1 / abs(u) + abs(v) / u**2),
            )
        verify("concentration slack", F(1, 24) - F(1, 48) >= F(2, 240))
        verify("Wronskian slack", F(1, 48) - F(1, 96) >= F(1, 240))


if __name__ == "__main__":
    positive_tests()
    translation_tests()
    for period, case in product([36, 39, 42, 48, 72], range(8)):
        ward_tests(period, case)
    errors()
    print(f"PASS {sum(checks.values())} exact checks in {len(checks)} groups")
    for key in sorted(checks):
        print(key, checks[key])
