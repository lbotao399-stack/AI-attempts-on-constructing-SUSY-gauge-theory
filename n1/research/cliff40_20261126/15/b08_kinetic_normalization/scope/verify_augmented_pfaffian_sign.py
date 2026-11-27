#!/usr/bin/env python3
"""Independent exact sign controls for a full four-tag source coefficient.

These are auxiliary eight-variable Grassmann calculations, not Wilson
configurations. Every physical variable and every source tag is retained.
"""

from functools import lru_cache
import hashlib
import json
from pathlib import Path

import sympy as s


def pfaffian(matrix):
    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return s.Integer(1)
        return s.expand(sum(
            (-1) ** (j + 1) * matrix[indices[0], indices[j]]
            * recurse(indices[1:j] + indices[j + 1:])
            for j in range(1, len(indices))
        ))
    return recurse(tuple(range(matrix.rows)))


def multiply_monomials(first, second):
    if first & second:
        return None
    inversions = sum((first >> (j + 1)).bit_count()
                     for j in range(second.bit_length()) if second >> j & 1)
    return first | second, (-1) ** inversions


def full_grassmann_coefficient(physical, source):
    size = physical.rows + source.rows
    exponent = []
    for i in range(physical.rows):
        for j in range(i + 1, physical.rows):
            if physical[i, j]:
                exponent.append(((1 << i) | (1 << j), -physical[i, j]))
        for j in range(source.rows):
            if source[j, i]:
                exponent.append(((1 << i) | (1 << (physical.rows + j)),
                                 -source[j, i]))
    polynomial = {0: s.Integer(1)}
    for monomial, coefficient in exponent:
        following = dict(polynomial)
        for old_monomial, old_coefficient in polynomial.items():
            product = multiply_monomials(old_monomial, monomial)
            if product is not None:
                index, sign = product
                following[index] = (following.get(index, 0)
                                    + sign * old_coefficient * coefficient)
        polynomial = {i: s.expand(v) for i, v in following.items() if v}
    return polynomial.get((1 << size) - 1, 0)


def augmented(physical, source):
    return physical.row_join(source.T).col_join(
        (-source).row_join(s.zeros(source.rows)))


pair = s.Matrix([[0, 1], [-1, 0]])
physical = s.diag(pair, 2 * pair, 3 * pair, 5 * pair)
physical[0, 3], physical[3, 0] = 7, -7
physical[2, 6], physical[6, 2] = 11, -11
source = s.Matrix([[1, 2, 0, 0, 1, 0, 0, 0],
                   [0, 1, 1, 0, 0, 2, 0, 0],
                   [0, 0, 1, 1, 0, 0, 3, 0],
                   [1, 0, 0, 1, 0, 0, 0, 4]])
checks = []
for label, current in (("full nonsingular physical matrix", physical),
                       ("full corank-four physical matrix",
                        s.diag(pair, 2 * pair, s.zeros(4)))):
    direct = full_grassmann_coefficient(current, source)
    matrix = pfaffian(augmented(current, source))
    assert direct == matrix and matrix != 0
    permuted = source.copy()
    permuted.row_swap(0, 1)
    reversed_value = full_grassmann_coefficient(current, permuted)
    assert reversed_value == -direct
    checks.append({"name": label, "passed": True,
                   "physical_rows": 8, "source_rows": 4,
                   "direct_full_grassmann_coefficient": str(direct),
                   "complete_augmented_pfaffian": str(matrix),
                   "after_one_source_transposition": str(reversed_value)})

here = Path(__file__).resolve().parent
certificate = {
    "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/acceptance_strategy",
    "human_operator": "Li Botao",
    "scope": "Independent auxiliary full Grassmann sign controls; no physical Wilson realization or arbitrary-volume claim.",
    "declared_grouped_checks": len(checks),
    "all_passed": True,
    "checks": checks,
    "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
(here / "augmented_pfaffian_sign_certificate.json").write_text(
    json.dumps(certificate, indent=2) + "\n")
print(json.dumps({"all_passed": True, "declared_grouped_checks": len(checks),
                  "values": [a["complete_augmented_pfaffian"] for a in checks]}))
