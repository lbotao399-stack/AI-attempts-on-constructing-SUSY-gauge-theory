"""Exact finite checks of the Wilson annuli and coincident-argument subtraction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod

counts = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def incidence():
    for side in (9, 27, 81):
        hist = Counter(i - j for i, j in product(range(side), repeat=2))
        for d in range(-side, side + 1):
            check("line", hist[d] == side - abs(d))
        for x in product(range(-4, 5), repeat=4):
            h = side // 9
            if not h**2 < sum(t * t for t in x) < 9 * h**2:
                continue
            exact = prod(hist[t] for t in x)
            weight = prod(1 - F(abs(t), side) for t in x)
            check("box", weight * side**4 == exact)
            check("cutoff", weight >= F(2, 3) ** 4)
            check("cancel", F(exact, side**4) / weight == 1)
    for r2 in range(9**5 + 1):
        check("shell", sum(9**p < r2 < 9 ** (p + 1) for p in range(5)) <= 1)


def kernel():
    # -d_i d_j (1/|x|^2), with the factor 1/4 and pi^(-2) suppressed.
    # Differentiate the quotient as a rational jet along each coordinate.
    for x in product(range(-3, 4), repeat=4):
        sq = sum(i**2 for i in x)
        if not sq:
            continue
        unit = range(4)
        for i, j in product(unit, repeat=2):
            # The e*f coefficient of the reciprocal of |x+e ei+f ej|^2.
            inv_e = -F(2 * x[i], sq**2)
            inv_f = -F(2 * x[j], sq**2)
            inv_ef = -(2 * x[i] * inv_f + 2 * x[j] * inv_e + F(2 * (i == j), sq)) / sq
            target = F(2 * (i == j) * sq - 8 * x[i] * x[j], sq**3)
            check("derivative", -inv_ef == target)
            if i == 1 and j == 2:
                check("mixed", -inv_ef / 4 == -F(2 * x[1] * x[2], sq**3))
        diag = F(sq - 2 * (x[0] ** 2 + x[1] ** 2), sq**3)
        other = F(sq - 2 * (x[2] ** 2 + x[3] ** 2), sq**3)
        check("opposite", diag + other == 0)
    # Exact midpoint integral of the piecewise affine radial functions.
    for n in range(2, 104, 2):
        centers = [F(2 * i + 1, 2 * n) for i in range(n)]
        check("diag-integral", sum(abs(1 - 2 * c) for c in centers) == F(n, 2))
        check("mixed-integral", 2 * sum(centers) == n)


def powers():
    for degree in range(1, 9):
        words = Counter(tuple(sorted(w)) for w in product(range(3), repeat=degree))
        for labels in combinations_with_replacement(range(3), degree):
            m = prod(factorial(x) for x in Counter(labels).values())
            check("polarize", words[labels] * m == factorial(degree))
    # Evaluation of products of differences versus all independent choices,
    # including repeated labels, coincidence at a corner, and opposite signs.
    pairs = [(2, 3, 0), (-1, 2, -1), (1, 1, 1), (0, 0, -2)]
    for k in range(1, 6):
        for data in product(pairs, repeat=k):
            power = prod(u * v - z**2 for u, v, z in data)
            expanded = 0
            for mask in product((0, 1), repeat=k):
                expanded += (-1) ** sum(mask) * prod(
                    z**2 if bit else u * v
                    for (u, v, z), bit in zip(data, mask, strict=True)
                )
            check("mixed-pair", power == expanded)
            check(
                "lipschitz",
                abs(power) <= prod(6 * max(abs(u - z), abs(v - z)) for u, v, z in data),
            )
    # A non-product symmetric test with the normalization of the exponential.
    for labels in ((1, 2), (1, 1, 0, 3), (3, 1, 0, 0, 1, 1)):
        degree = len(labels)
        for k in range(1, degree // 2 + 1):
            for perm in permutations(labels):
                value = 0
                for bits in product((0, 1), repeat=k):
                    pos = list(perm)
                    for i, bit in enumerate(bits):
                        if bit:
                            pos[2 * i : 2 * i + 2] = [0, 0]
                    value += (-1) ** sum(bits) * max(pos)
                check("holder", abs(value) <= 2 ** (k - 1) * max(perm[:2]))
    for beta in range(2, 13):
        for alpha_den in range(1, 6):
            # Choose d^(1/alpha_den) at most beta^-5 at integer powers.
            for power in range(5, 14):
                d = F(1, beta ** (power * alpha_den))
                v = F(1, beta**power)
                check("modulus", v**alpha_den == d)
                for k in range(1, 19):
                    check("radius", (v * beta**5) ** k <= v * beta**5)


if __name__ == "__main__":
    incidence()
    kernel()
    powers()
    print(dict(sorted(counts.items())))
    print("PASS", sum(counts.values()))
