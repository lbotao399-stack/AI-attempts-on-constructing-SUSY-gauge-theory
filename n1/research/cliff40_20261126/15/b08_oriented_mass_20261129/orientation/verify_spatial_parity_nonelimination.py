#!/usr/bin/env python3
"""Exact original Clifford, full-clover and oriented-measure parity checks.

These checks establish a non-elimination statement. They do not evaluate
the Wilson physical mixed center, its determinant or a mass-tuning limit.
"""

from collections import Counter
import hashlib
import json
from pathlib import Path

import sympy as sp


def run():
    groups = {}

    def check(group, statement):
        assert statement, group
        groups[group] = groups.get(group, 0) + 1

    def equal(group, left, right):
        check(group, all(sp.simplify(entry) == 0 for entry in left - right))

    # This is the pinned original representation, not a reduced spinor.
    zero2 = sp.zeros(2)
    identity4 = sp.eye(4)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    gamma0 = sp.diag(1, 1, -1, -1)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [gamma0] + [zero2.row_join(sp.I * value).col_join(
        (-sp.I * value).row_join(zero2)) for value in sigma]
    parity_spin = sp.I * gamma0

    equal("majorana_action_and_coherent_adjoint", gamma0.T * charge * gamma0,
          -charge)
    equal("majorana_action_and_coherent_adjoint",
          parity_spin.T * charge * parity_spin, charge)
    equal("majorana_action_and_coherent_adjoint",
          parity_spin.conjugate().T * parity_spin, identity4)
    equal("majorana_action_and_coherent_adjoint",
          parity_spin.conjugate() * (-charge * gamma0),
          (-charge * gamma0) * parity_spin)
    equal("majorana_action_and_coherent_adjoint", parity_spin**2, -identity4)

    for mu in range(4):
        for sign in (-1, 1):
            equal("complete_wilson_hopping_spin_factors",
                  parity_spin.inv() * (identity4 + sign * gamma[mu])
                  * parity_spin,
                  identity4 + sign * (1 if mu == 0 else -1) * gamma[mu])

    def inverse(path):
        return tuple((axis, -sign) for axis, sign in reversed(path))

    def reflect(path):
        return tuple((axis, sign if axis == 0 else -sign)
                     for axis, sign in path)

    leaf_permutations = {}
    for mu in range(4):
        for nu in range(mu + 1, 4):
            positive_mu, positive_nu = (mu, 1), (nu, 1)
            negative_mu, negative_nu = (mu, -1), (nu, -1)
            leaves = [
                (positive_mu, positive_nu, negative_mu, negative_nu),
                (positive_nu, negative_mu, negative_nu, positive_mu),
                (negative_mu, negative_nu, positive_mu, positive_nu),
                (negative_nu, positive_mu, positive_nu, negative_mu),
            ]
            sign = -1 if mu == 0 else 1
            targets = [inverse(leaf) for leaf in leaves] if sign == -1 else leaves
            permutation = [targets.index(reflect(leaf)) for leaf in leaves]
            check("all_clover_leaves_and_full_curvature",
                  sorted(permutation) == list(range(4)))
            for leaf in leaves:
                check("all_clover_leaves_and_full_curvature", reflect(leaf) in targets)
            # The complete based group-algebra numerator: all P-P^{-1} terms.
            original = Counter()
            transformed = Counter()
            for leaf in leaves:
                original[leaf] += 1
                original[inverse(leaf)] -= 1
                transformed[reflect(leaf)] += 1
                transformed[inverse(reflect(leaf))] -= 1
            check("all_clover_leaves_and_full_curvature",
                  all(transformed[word] == sign * original[word]
                      for word in set(original) | set(transformed)))
            equal("complete_source_spinors",
                  sign * gamma[mu] * gamma[nu] * parity_spin,
                  parity_spin * gamma[mu] * gamma[nu])
            leaf_permutations[f"{mu}{nu}"] = permutation

    check("oriented_berezin_measure", parity_spin.det() == 1)
    full_site = sp.kronecker_product(sp.eye(3), parity_spin)
    check("oriented_berezin_measure", full_site.shape == (12, 12))
    check("oriented_berezin_measure", full_site.det() == 1)
    site_swap = sp.zeros(12).row_join(sp.eye(12)).col_join(
        sp.eye(12).row_join(sp.zeros(12)))
    check("oriented_berezin_measure", site_swap.det() == (-1)**(12 * 12) == 1)

    # The two original contractions are tested on all matrix entries at once.
    covariance = sp.Matrix(4, 4, sp.symbols("covariance_0:16"))
    transformed_covariance = parity_spin * covariance * parity_spin.T
    check("both_original_signed_readouts",
          sp.expand((charge * transformed_covariance).trace()
                    - (charge * covariance).trace()) == 0)
    check("both_original_signed_readouts",
          sp.expand((charge * gamma0 * transformed_covariance).trace()
                    - (charge * gamma0 * covariance).trace()) == 0)
    equal("both_original_signed_readouts", transformed_covariance,
          -gamma0 * covariance * gamma0.T)

    report = {
        "status": "passed",
        "scope": "exact spatial-parity non-elimination; no physical signed center",
        "input_commit": "c8b274878f901690f7f3a9e6861bcdaba3c1fdf3",
        "groups": groups,
        "group_count": len(groups),
        "assertion_count": sum(groups.values()),
        "complete_clover_leaf_permutations": leaf_permutations,
        "no_physical_mass_or_determinant_certificate": True,
        "completion_increment": "0",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
