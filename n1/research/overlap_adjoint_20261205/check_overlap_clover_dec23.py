"""Exact overlap polynomial, projector, chiral saturation and current checks."""

from collections import Counter
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import prod
from pathlib import Path

source = (
    Path(__file__).resolve().parents[1]
    / "november_majorana_transfer_20261201"
    / "check_wilson_clover_dec23.py"
)
spec = spec_from_file_location("paired", source)
paired = module_from_spec(spec)
spec.loader.exec_module(paired)
check, eye, mul, transpose = paired.check, paired.eye, paired.mul, paired.transpose
pf, det, skew = paired.pf, paired.det, paired.skew


def linear(a, b, x, y):
    return [
        [x * u + y * v for u, v in zip(r, s, strict=True)]
        for r, s in zip(a, b, strict=True)
    ]


def sub(a, rows):
    return [[a[i][j] for j in rows] for i in rows]


def mixed_pairs():
    # s^2 + s sqrt(1-s^2) times a complex structure, in real coordinates.
    # Two opposite chiralities with charge J and -J respectively.
    c = skew([1, -1])
    inv_c = transpose(c)
    identity = eye(4)
    gamma = [[(1 if i < 2 else -1) * x for x in row] for i, row in enumerate(identity)]
    complex_structure = [
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [-1, 0, 0, 0],
        [0, -1, 0, 0],
    ]
    for u in range(1, 12):
        s, t = F(2 * u, 1 + u**2), F(u**2 - 1, 1 + u**2)
        for x in (s, -s):
            d = linear(identity, complex_structure, x * x, x * t)
            check(
                "circle",
                mul(transpose(d), d) == linear(d, transpose(d), F(1, 2), F(1, 2)),
            )
            check("gamma Hermiticity", mul(mul(gamma, d), gamma) == transpose(d))
            for j in range(9):
                m = F(j, 8)
                dm = linear(identity, d, m, 1 - m)
                sigma2 = m**2 + (1 - m**2) * x**2
                check(
                    "mass shift",
                    mul(dm, transpose(dm)) == linear(identity, identity, sigma2, 0),
                )
                check("charge transpose", mul(transpose(dm), c) == mul(c, dm))
                inv = linear(identity, transpose(dm), 0, 1 / sigma2)
                block = mul(inv, inv_c)
                check("current first", mul(mul(block, transpose(dm)), c) == identity)
                for half in ((0, 1), (2, 3)):
                    scalar = (m + (1 - m) * s**2) / sigma2
                    check(
                        "equal chirality block",
                        sub(block, half) == linear(sub(inv_c, half), eye(2), scalar, 0),
                    )
                    if not m:
                        check(
                            "zero mass regular contact",
                            sub(block, half) == sub(inv_c, half),
                        )
                if m == 1:
                    check("unit mass", dm == identity)


def chiral():
    # Eight coordinates, first four positive, remaining four negative.
    # The occupied pair list is kept as a multiset, including all zeros.
    for spectrum in (
        (0, 0, 1, 1),
        (1, 1, 0, 0),
        (0, 1, 0, 1),
        (0, 0, 0, 0),
        (1, 1, 1, 1),
    ):
        c = (1, 1, -1, -1)
        a = skew([x * y for x, y in zip(c, spectrum, strict=True)])
        zeros = tuple(i for i, s in enumerate(spectrum) if not s)
        for chirality in (0, 1):
            for count in range(3):
                for selected in combinations(range(4), 2 * count):
                    for mix in (False, True):
                        rows = [
                            [
                                int(j // 4 == chirality)
                                * (int(i == j % 4) + mix * (i + 1) * (j % 4 + 2))
                                for j in range(8)
                            ]
                            for i in selected
                        ]
                        border = [[0] * len(rows) + r for r in rows] + [
                            [-r[i] for r in rows] + a[i] for i in range(8)
                        ]
                        atoms = Counter()
                        for pairs in combinations(range(4), count):
                            cols = [2 * i + j for i in pairs for j in range(2)]
                            coeff = det([[r[j] for j in cols] for r in rows])
                            coeff *= prod(
                                -1 if i in pairs else s * c[i]
                                for i, s in enumerate(spectrum)
                            )
                            if coeff:
                                atoms[tuple(sorted(spectrum[i] for i in pairs))] += (
                                    coeff
                                )
                        check(
                            "undivided chiral Pfaffian",
                            pf(border) == sum(atoms.values()),
                        )
                        for marks, coefficient in atoms.items():
                            if coefficient:
                                check(
                                    "zero mark multiplicity",
                                    marks.count(0) == len(zeros),
                                )
                        if any(i // 2 != chirality for i in zeros):
                            check(
                                "missing kernel direction",
                                sum(map(abs, atoms.values())) == 0,
                            )
                        if len(zeros) > count:
                            check("short chiral list", pf(border) == 0)
                        if (
                            len(zeros) == 2
                            and len(rows) == 4
                            and zeros[0] // 2 == zeros[1] // 2 == chirality
                        ):
                            check("visible charge four", pf(border) != 0)
                        if not zeros:
                            check(
                                "regular marks",
                                pf(border)
                                == pf(
                                    mul(
                                        mul(rows, skew([-x for x in c])),
                                        transpose(rows),
                                    )
                                ),
                            )


def occupied_spectrum():
    # Two visible zero pairs and two distinct nonreal conjugate spectral
    # blocks. Vary the three block weights independently, including deletion.
    a = [[0] * 16 for _ in range(16)]
    for i in (4, 6):
        a[i][i + 1], a[i + 1][i] = -1, 1
    for offset, s, t in ((8, F(3, 5), F(4, 5)), (12, F(4, 5), F(3, 5))):
        for r, q, u in [(0, 1, s * s), (0, 3, s * t), (1, 2, -s * t), (2, 3, -s * s)]:
            i, j = offset + r, offset + q
            a[i][j], a[j][i] = u, -u
    active = [0, 1, 2, 3, 8, 9, 12, 13]
    for k in (2, 3, 4):
        v = [
            [int(i == j) + (i + 1) * (j + 2) + int(j == i + 2) for j in range(8)]
            for i in range(2 * k)
        ]
        for z0, z1, z2 in product((0, 1, -2), repeat=3):
            weights = (z0, z0, z1, z2)
            rows = [
                [
                    (
                        r[active.index(i)] * weights[active.index(i) // 2]
                        if i in active
                        else 0
                    )
                    for i in range(16)
                ]
                for r in v
            ]
            border = [[0] * len(rows) + r for r in rows] + [
                [-r[i] for r in rows] + a[i] for i in range(16)
            ]
            expected = 0
            for other in combinations((2, 3), k - 2):
                pairs = (0, 1) + other
                m = det([[r[2 * j + c] for j in pairs for c in (0, 1)] for r in v])
                expected += (-1) ** k * m * prod(weights[j] ** 2 for j in pairs)
            check(
                "saturated distinct regular marks", pf(border) == F(144, 625) * expected
            )
            if (z0, z1, z2) == (1, 1, 1):
                check("visible mixed spectral list", expected != 0)


def response():
    for i, j in combinations(range(1, 5), 2):
        word = (i, j, 4)
        parity = sum(m > n for k, m in enumerate(word) for n in word[k + 1 :])
        blade = tuple(t for t in range(1, 5) if word.count(t) % 2)
        check(
            "increasing temporal blade",
            ((-1) ** parity, blade) == (1, (i,) if j == 4 else (i, j, 4)),
        )
    for p, q in combinations(combinations(range(1, 5), 2), 2):
        check("spatial sign at fixed time", bool((set(p) ^ set(q)) - {4}))
    for a, b, x, y in product(range(1, 5), range(1, 5), range(-3, 4), range(-3, 4)):
        r, s = -a * x, b * (y - x)
        check("overlap current inverse", (-F(r, a), F(s, b) - F(r, a)) == (x, y))
        check("overlap determinant", det([[-a, 0], [-b, b]]) == -a * b)
        for t in (F(1, 3), F(1, 2)):
            g = [[a, t], [t, b]]
            right = mul([[-x, -y]], g)
            check(
                "type inversion",
                mul(right, [[-b, t], [t, -a]]) == [[x * det(g), y * det(g)]],
            )
    check("mass and projection", 2 * F(1, 60) - F(1, 40) == F(1, 120))
    check("weighted exceptional power", (1 + F(1, 40)) / 2 == F(41, 80) < 1)
    check("slab estimate", F(1, 16) > 2 * F(1, 60))
    check("projection scale", F(1, 10) - F(1, 12) == F(1, 60))


if __name__ == "__main__":
    paired.exterior(sign=1)
    # Here only the finite two-form and Clifford algebra use the common routine.
    paired.planes()
    mixed_pairs()
    chiral()
    occupied_spectrum()
    response()
    paired.report()
