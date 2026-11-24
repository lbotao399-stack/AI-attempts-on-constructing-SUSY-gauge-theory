#!/usr/bin/env python3
"""Exact Abelian link tests for all 21 actual summed clover FF operators.

This computes coefficients of the physical SU(2) exponentials, not a
replacement of the physical field space. Every omitted Taylor degree
remains in the exact normal-form remainder.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import random

import numpy as np
import sympy as sp


PERIOD = 9
PLANES = list(combinations(range(4), 2))
CHANNELS = list(combinations_with_replacement(range(6), 2))
SEED = 20261124013
OUT = Path(__file__).with_name("finite_cutoff_gauge_probes_certificate.json")


def clover_responses(pattern):
    links = np.zeros((PERIOD,) * 4 + (4,), dtype=np.int64)
    for x, direction, coefficient in pattern:
        links[tuple(x) + (direction,)] = coefficient
    linear = []
    cubic = []
    for mu, nu in PLANES:
        flux = (links[..., mu] + np.roll(links[..., nu], -1, axis=mu)
                - np.roll(links[..., mu], -1, axis=nu) - links[..., nu])
        leaves = [flux, np.roll(flux, 1, axis=mu),
                  np.roll(np.roll(flux, 1, axis=mu), 1, axis=nu),
                  np.roll(flux, 1, axis=nu)]
        linear.append(sum(leaves))
        cubic.append(sum(leaf ** 3 for leaf in leaves))
    quadratic = [int(np.sum(linear[p] * linear[q])) for p, q in CHANNELS]
    fourth = [int(np.sum(linear[p] * cubic[q] + cubic[p] * linear[q]))
              for p, q in CHANNELS]
    return quadratic, fourth


def fraction_string(value):
    value = sp.Rational(value)
    return str(value.p) if value.q == 1 else f"{value.p}/{value.q}"


def main():
    rng = random.Random(SEED)
    choices = [(x, mu) for x in product(range(3, 6), repeat=4) for mu in range(4)]
    rows = []
    probes = []
    candidate_fourth = []
    rank = 0
    for serial in range(1, 1001):
        pattern = [(list(x), mu, rng.choice((-1, 1)))
                   for x, mu in choices if rng.randrange(4) == 0]
        quadratic, fourth = clover_responses(pattern)
        candidate_fourth.append((serial, pattern, fourth))
        next_rank = sp.Matrix(rows + [quadratic]).rank()
        if next_rank > rank:
            rows.append(quadratic)
            probes.append({"serial": serial, "degree": 2, "links": pattern})
            rank = next_rank
        if rank == 20:
            break
    assert rank == 20

    null = sp.Matrix(rows).nullspace()
    assert len(null) == 1
    expected_null = sp.zeros(21, 1)
    expected_null[CHANNELS.index((0, 5))] = 1
    expected_null[CHANNELS.index((1, 4))] = -1
    expected_null[CHANNELS.index((2, 3))] = 1
    assert sp.Matrix(rows) * expected_null == sp.zeros(20, 1)

    for serial, pattern, fourth in candidate_fourth:
        if (sp.Matrix([fourth]) * expected_null)[0] != 0:
            rows.append(fourth)
            probes.append({"serial": serial, "degree": 4, "links": pattern})
            break
    else:
        raise AssertionError("No fourth-order theta test found")

    integer_matrix = sp.Matrix(rows)
    response = sp.diag(*([sp.Rational(-1, 32)] * 20 + [sp.Rational(1, 768)])) * integer_matrix
    inverse = response.inv()
    assert inverse * response == sp.eye(21)
    assert response * inverse == sp.eye(21)
    column_sums = [sum(abs(inverse[i, j]) for i in range(21)) for j in range(21)]
    k2 = sum(column_sums[:20])
    k4 = column_sums[20]
    theta_response = (response * expected_null)[20]
    certificate = {
        "author": "GPT-6 Astra Pro, extraction agent",
        "human_operator": "Li Botao",
        "period": PERIOD,
        "seed": SEED,
        "generator": "T=-i sigma_3/2; U_e(t)=exp(t k_e T)",
        "planes": PLANES,
        "channels": [[PLANES[p], PLANES[q]] for p, q in CHANNELS],
        "quadratic_rank": rank,
        "full_rank": integer_matrix.rank(),
        "quadratic_null_vector": list(map(int, expected_null)),
        "fourth_theta_response": fraction_string(theta_response),
        "integer_response_matrix": rows,
        "integer_response_determinant": str(integer_matrix.det()),
        "response_row_scales": ["-1/32"] * 20 + ["1/768"],
        "inverse_response_matrix": [[fraction_string(inverse[i, j]) for j in range(21)]
                                    for i in range(21)],
        "inverse_column_l1": list(map(fraction_string, column_sums)),
        "quadratic_inverse_l1_total": fraction_string(k2),
        "fourth_inverse_l1_total": fraction_string(k4),
        "probe_anchor_bound": 81,
        "probes": probes,
        "exact_inverse_left_residual_zero": True,
        "exact_inverse_right_residual_zero": True,
        "scope": "Exact finite-cutoff coefficient left inverse; no continuum irrelevance estimate.",
    }
    OUT.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({key: certificate[key] for key in (
        "quadratic_rank", "full_rank", "fourth_theta_response",
        "integer_response_determinant", "quadratic_inverse_l1_total",
        "fourth_inverse_l1_total", "exact_inverse_left_residual_zero",
        "exact_inverse_right_residual_zero")}, indent=2))


if __name__ == "__main__":
    main()
