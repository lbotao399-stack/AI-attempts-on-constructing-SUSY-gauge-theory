#!/usr/bin/env python3
"""Exact exterior-algebra support for the complete point-split cubic check."""

import itertools
import json
import sympy as s


pauli = (
    s.Matrix([[0, 1], [1, 0]]),
    s.Matrix([[0, -s.I], [s.I, 0]]),
    s.diag(1, -1),
)
gamma = [s.diag(1, 1, -1, -1)]
gamma.extend(
    s.BlockMatrix([[s.zeros(2), s.I * p], [-s.I * p, s.zeros(2)]]).as_explicit()
    for p in pauli
)
charge = gamma[0] * gamma[2]


def add_monomial(output, variables, coefficient):
    if not coefficient or len(set(variables)) != len(variables):
        return
    inversions = sum(variables[i] > variables[j]
                     for i in range(len(variables))
                     for j in range(i + 1, len(variables)))
    key = tuple(sorted(variables))
    value = s.expand(output.get(key, s.S.Zero)
                     + (-1) ** inversions * coefficient)
    if value:
        output[key] = value
    elif key in output:
        del output[key]


def variable(site, color, spin):
    return 12 * site + 4 * color + spin


def complete_cubic(directions, identify_neighbors=False, temporal_sign=1):
    outputs = [dict() for _ in range(4)]
    for mu in directions:
        for j, a, b in itertools.permutations(range(3)):
            adjoint = s.LeviCivita(j, b, a)
            for forward in (True, False):
                site = 1 + 2 * mu + (0 if forward else 1)
                if identify_neighbors:
                    site = 0
                sign = -1 if forward else 1
                kernel = charge * (s.eye(4) + sign * gamma[mu])
                seam = temporal_sign if mu == 0 else 1
                for output in range(4):
                    for first in range(4):
                        exterior = gamma[mu][output, first]
                        if not exterior:
                            continue
                        for second in range(4):
                            for third in range(4):
                                coefficient = (sign * seam * adjoint * exterior
                                               * kernel[second, third])
                                add_monomial(outputs[output], (
                                    variable(0, j, first),
                                    variable(0, a, second),
                                    variable(site, b, third),
                                ), coefficient)
    return outputs


def summary(outputs):
    return {
        "nonzero_monomials_per_spinor_output": [len(row) for row in outputs],
        "coefficient_square_sum_per_spinor_output": [
            str(s.expand(sum(s.conjugate(value) * value for value in row.values())))
            for row in outputs
        ],
    }


if __name__ == "__main__":
    for key, directions, collapsed in (
        ("complete_point_split", range(4), False),
        ("complete_coincident_fierz", range(4), True),
        ("spatial_coincident_only", range(1, 4), True),
    ):
        print(json.dumps({"name": key, **summary(complete_cubic(directions, collapsed))}))
    print(json.dumps({"name": "complete_point_split_temporal_sign_reversed",
                      **summary(complete_cubic(range(4), False, -1))}))
