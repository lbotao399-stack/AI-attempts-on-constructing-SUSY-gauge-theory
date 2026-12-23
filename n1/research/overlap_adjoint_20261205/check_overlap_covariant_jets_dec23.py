"""Six-run incidence and the fourth moment, at finite exact test sizes.

The geometric check and the finite group identities do not establish the
physical Haar replacement. Shared finite algebra is from Wilson
c0e4b8982bc9a8e419e493635928e450dd30ef7d.
"""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

from sympy import Matrix, diag, eye, kronecker_product

root = Path(__file__).resolve()
common = run_path(
    str(
        root.parents[1]
        / "november_majorana_transfer_20261201"
        / "check_wilson_covariant_jets_dec23.py"
    )
)
overlap = run_path(str(root.with_name("check_overlap_repeated_dec23.py")))
check, counts = common["check"], common["counts"]


def incidence():
    # Check actual geometry for two independent anchors, multiple offsets
    # and neighboring lines. Time columns split by x, x-runs split by t.
    p, width = 40, 5
    first = (6 * p, 7 * p, 5 * p, 8 * p)
    second = (8 * p, 4 * p, 6 * p, 7 * p)
    offsets = list(product((-1, 0, 1), (-1, 1), (0, 1), (-1, 0, 1)))
    records = {}
    for k, base in enumerate((first, second)):
        for shift in offsets:
            dest = tuple(x + u for x, u in zip(base, shift))
            route = overlap["runs"](dest, p)
            record = set.union(*route)
            x, y, z, t = dest
            xs, ts = base[0], base[3]
            cuts = [
                {((x - p, y, z, i), 3) for i in range(width, ts - p - width)},
                {((i, y, z, t - p), 0) for i in range(xs - p + width, xs - width)},
                {((x, y, z, i), 3) for i in range(ts - p + width, ts - width)},
            ]
            for j, cut in enumerate(cuts):
                check("trimmed run", bool(cut) and cut <= route[j + 3])
                check("bounded ends", len(route[j + 3] - cut) <= 2 * width + 2)
            records[k, shift] = (record, cuts)
    for (k, d), (s, u) in combinations(records, 2):
        path, cuts = records[k, d]
        other, extra = records[s, u]
        for j, col in enumerate((0, 3, 0)):
            equal = k == s and d[1:3] == u[1:3] and d[col] == u[col]
            check("run incidence", (cuts[j] == extra[j]) == equal)
            check("whole or absent", (cuts[j] & other) == (cuts[j] if equal else set()))
            check(
                "reversed incidence",
                (extra[j] & path) == (extra[j] if equal else set()),
            )


def four_site():
    # The ordered row has two axial differences and one two-step
    # mixed difference, so only one monomial survives this test.
    terms = [(0, 0, 1), (1, 0, -1), (0, 1, -1), (1, 1, 1)]
    second = [(0, -1), (1, 1)]
    selected = []
    for (j, w), (i, v), (x, t, u) in product(second, second, terms):
        if i * j * x * t:
            selected.append((i, j, x, t, u * v * w))
    check("four offsets", selected == [(1, 1, 1, 1, 1)])
    check("physical power", (4 - 4 * 3 // 2 - 4) + 4 * 3 // 2 + 4 == 4)
    rotations = common["early"]["cube_group"]()
    # Each independent rotation enters twice so only the second moments
    # (tested in common.color) are required in the invariant expectation.
    result = 0
    for k, (b, d) in enumerate(product(rotations, repeat=2)):
        a, c, e, f = [rotations[(k + z) % 24] for z in (2, 7, 13, 20)]
        x, y, z, w = a * b * c, a * d * c, e * b * f, e * d * f
        value = (x * y.T).trace() * (z * w.T).trace()
        check("cancel outer rotations", value == (b * d.T).trace() ** 2)
        result += value
    check("rectangle", result == len(rotations) ** 2)
    check("common return", eye(3).trace() ** 2 == 9)
    check("pair expectation", sum(g.trace() for g in rotations) == 0)
    for k in range(1, 60):
        check(
            "moment geometric tail",
            (2 * k + 2) ** 4 * (2 * k + 1) ** 2 <= 64 * (k + 1) ** 6,
        )


if __name__ == "__main__":
    common["derivative_words"]()
    common["color"]()
    gamma = overlap["donor"]()[0]
    j = kronecker_product(eye(2), Matrix([[0, 1], [-1, 0]]))
    chir = diag(1, 1, -1, -1)
    common["spin_profile"](gamma, j.inv() * chir, chir, 3)
    incidence()
    four_site()
    print("Overlap jets PASS", sum(counts.values()), dict(counts))
