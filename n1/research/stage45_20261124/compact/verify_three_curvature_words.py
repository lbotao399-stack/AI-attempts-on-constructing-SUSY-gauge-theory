"""Exact noncommuting certificates for the three-curvature word identities.

Author: GPT-6 Astra Pro, compact agent. Operator: Li Botao.
24 November 2026, Pacific date. Parent Issue 72.

Every arithmetic operation uses rational numbers. This checks finite
identities and complete lattice fillings, not the analytic C15 closure.
"""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


ZERO = (Fraction(0),) * 4
ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, c):
    return tuple(c * x for x in a)


def mul(a, b):
    return (
        a[0] * b[0] - sum(a[i] * b[i] for i in range(1, 4)),
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] + a[2] * b[0] + a[3] * b[1] - a[1] * b[3],
        a[0] * b[3] + a[3] * b[0] + a[1] * b[2] - a[2] * b[1],
    )


def inv(a):
    assert sum(x * x for x in a) == 1
    return (a[0], -a[1], -a[2], -a[3])


def product(factors):
    result = ONE
    for factor in factors:
        result = mul(result, factor)
    return result


def stereographic(x):
    denominator = 1 + sum(t * t for t in x)
    result = ((1 - sum(t * t for t in x)) / denominator,) + tuple(
        2 * t / denominator for t in x
    )
    assert sum(t * t for t in result) == 1
    return result


def check_ordered_identity(factors):
    chords = [add(u, scale(ONE, -1)) for u in factors]
    rhs = ONE
    for chord in chords:
        rhs = add(rhs, chord)
    for i, j in combinations(range(len(factors)), 2):
        rhs = add(rhs, mul(chords[i], chords[j]))
    for i, j, k in combinations(range(len(factors)), 3):
        rhs = add(rhs, product(
            [chords[i], chords[j], chords[k], *factors[k + 1:]]
        ))
    assert rhs == product(factors)


def check_scalar_identity(base, word):
    factors = [base[abs(e) - 1] if e > 0 else inv(base[-e - 1])
               for e in word]
    chords = [add(u, scale(ONE, -1)) for u in factors]
    vector = tuple(sum(u[c] for u in factors) for c in range(1, 4))
    quadratic = sum(x * x for x in vector) / 2
    radial = [(u[0] - 1) for u in factors]
    rhs = sum(x * x for x in radial) / 2
    rhs -= sum(radial[i] * radial[j]
               for i, j in combinations(range(len(word)), 2))
    rhs -= sum(product([chords[i], chords[j], chords[k],
                        *factors[k + 1:]])[0]
               for i, j, k in combinations(range(len(word)), 3))
    assert 1 - product(factors)[0] - quadratic == rhs
    check_ordered_identity(factors)
    return 1 - product(factors)[0], quadratic, rhs


def move(point, step):
    result = list(point)
    result[abs(step) - 1] += 1 if step > 0 else -1
    return tuple(result)


def edge(point, step):
    if step < 0:
        return inv(edge(move(point, step), -step))
    seed = sum((i + 2) * x for i, x in enumerate(point)) + 5 * step
    return stereographic(tuple(
        Fraction(((seed + 3 * i + i * i) % 11) - 5, 7 + i)
        for i in range(3)
    ))


def transport(word, start=(0, 0, 0, 0)):
    result = ONE
    point = start
    for step in word:
        result = mul(result, edge(point, step))
        point = move(point, step)
    return result, point


def check_filling(word):
    original, endpoint = transport(word)
    assert endpoint == (0, 0, 0, 0)
    current = list(word)
    factors = []
    states = [original]
    length = len(word)
    while True:
        swap = next((i for i in range(len(current) - 1)
                     if abs(current[i]) > abs(current[i + 1])), None)
        if swap is None:
            break
        a, b = current[swap:swap + 2]
        prefix, point = transport(current[:swap])
        plaquette, final_point = transport([a, b, -a, -b], point)
        assert final_point == point
        based = product([prefix, plaquette, inv(prefix)])
        old, _ = transport(current)
        current[swap:swap + 2] = [b, a]
        new, _ = transport(current)
        assert mul(old, inv(new)) == based
        assert len(current) <= length
        factors.append(based)
        states.append(new)
    assert transport(current)[0] == ONE
    assert len(factors) <= length * (length - 1) // 2
    assert product(factors) == original
    for k in range(len(factors) + 1):
        assert product(factors[k:]) == states[k]
    first_order = ZERO
    for i, factor in enumerate(factors):
        first_order = add(first_order, mul(
            add(factor, scale(ONE, -1)), states[i + 1]
        ))
    assert first_order == add(original, scale(ONE, -1))
    check_ordered_identity(factors)
    return {"length": length, "interchanges": len(factors),
            "nontrivial": original != ONE}


def main():
    base = [
        stereographic(tuple(Fraction(x, 7 + i) for x in triple))
        for i, triple in enumerate([(1, 2, 3), (-2, 3, 1), (3, 1, -2)])
    ]
    words = [
        [1], [-1], [1, 2], [1, -2], [1, 2, 3],
        [1, 2, -1, -2], [1, 2, 3, -2, -1, -3],
        [1, -2, 3, 1, -3, 2, -1, -1],
        [3, 2, 1, -3, -2, -1, 2, 3, -2, -3],
    ]
    for word in words:
        check_scalar_identity(base, word)

    family = [(1, [1, 2]), (1, [1, -2]),
              (-2, [1]), (-2, [2])]
    hessian = [[0, 0], [0, 0]]
    total = Fraction(0)
    residual = Fraction(0)
    for coefficient, word in family:
        counts = [sum((1 if e > 0 else -1) for e in word if abs(e) == k)
                  for k in (1, 2)]
        for i in range(2):
            for j in range(2):
                hessian[i][j] += coefficient * counts[i] * counts[j]
        value, quadratic, remainder = check_scalar_identity(base, word)
        total += coefficient * value
        residual += coefficient * remainder
    assert hessian == [[0, 0], [0, 0]]
    assert total == residual == -2 * (1 - base[0][0]) * (1 - base[1][0])
    assert total != 0

    lattice_words = [
        [2, 1, -2, -1],
        [1, 3, -1, -3],
        [-2, 4, 2, -4],
        [3, 2, 1, -3, -2, -1],
        [4, -1, 2, -4, 1, -2],
        [-3, -2, -1, 3, 2, 1],
        [4, 3, 2, 1, -4, -3, -2, -1],
        [1, 2, -3, 4, -1, -2, 3, -4],
        [3, 1, 2, -3, 4, -1, -2, -4],
        [4, 2, -1, -3, -4, -2, 1, 3],
    ]
    filling_checks = [check_filling(word) for word in lattice_words]
    assert all(check["nontrivial"] for check in filling_checks)
    certificate = {
        "author": "GPT-6 Astra Pro, compact agent",
        "operator": "Li Botao",
        "date": "2026-11-24 Pacific",
        "parent_issue": 72,
        "arithmetic": "exact rational Hamilton quaternions",
        "complete_scalar_word_checks": len(words),
        "zero_hessian_family_matrix": hessian,
        "zero_hessian_nonlinear_value": str(total),
        "complete_noncommuting_lattice_fillings": filling_checks,
        "identities": [
            "all ordered terms after the third mark remain in the suffix",
            "full SU(2) scalar quadratic subtraction and radial terms",
            "zero-Hessian four-word family, with a nonzero full remainder",
            "each elementary interchange is the actual based plaquette",
            "every complete filling suffix equals its intermediate boundary",
            "first-order and three-mark filling identities",
        ],
        "scope": (
            "Finite noncommuting identities only. This certificate does not "
            "prove uniform regrouping, nonlinear stationary contraction, "
            "compact-history locality, or C15 closure."
        ),
    }
    path = Path(__file__).with_name("three_curvature_words_certificate.json")
    path.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"passed": True,
                      "word_checks": len(words),
                      "lattice_fillings": len(filling_checks),
                      "certificate": str(path)}, indent=2))


if __name__ == "__main__":
    main()
