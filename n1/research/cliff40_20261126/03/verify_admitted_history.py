#!/usr/bin/env python3
"""Exact finite checks for admitted_curved_history.md.

No floating point, numerical spectrum, or sampling is used.  These finite
identities do not certify the written volume/history-uniform proof.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import platform

import sympy as sp


HERE = Path(__file__).resolve().parent


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def zero_matrix(matrix, label):
    entries = [sp.cancel(entry) for entry in matrix]
    check(all(entry == 0 for entry in entries), label)
    return len(entries)


def centered_digits_and_contacts():
    calendars = [(3,), (5,), (7,), (3, 5), (5, 3), (3, 7),
                 (7, 3), (3, 5, 3), (5, 3, 5), (7, 5, 3),
                 (3, 3, 3, 3)]
    digits_checked = 0
    filter_pair_checks = 0
    thermal_cases = 0
    records = []
    for ratios in calendars:
        total = 1
        digits = [0]
        contact = Fraction(0)
        for ratio in ratios:
            digits = [old + total * digit
                      for old in digits
                      for digit in range(-(ratio - 1) // 2,
                                         (ratio - 1) // 2 + 1)]
            total *= ratio
            contact = (1 + contact) / ratio
        check(sorted(digits) == list(range(-(total - 1) // 2,
                                          (total - 1) // 2 + 1)),
              ("mixed centered digit bijection", ratios))
        digits_checked += total
        suffix = 1
        expanded = Fraction(0)
        for ratio in reversed(ratios):
            suffix *= ratio
            expanded += Fraction(1, suffix)
        check(contact == expanded, ("full contact", ratios))
        check(Fraction(1, ratios[-1]) <= contact
              < Fraction(3, 2 * ratios[-1]) <= Fraction(1, 2),
              ("contact range", ratios))

        # Character orthogonality kills all pair sums except multiples
        # of total.  The centered interval admits only the multiple zero.
        coefficients = Counter()
        for left in digits:
            for right in digits:
                filter_pair_checks += 1
                if (left + right) % total == 0:
                    coefficients[left + right] += 1
        check(coefficients == {0: total},
              ("full squared-filter alias normalization", ratios))
        check(Fraction(coefficients[0] * total, total * total) == 1,
              ("normalization factors", ratios))

        # In units of pi, every thermal coarse mode and every alias
        # supplies exactly one thermal fine mode.  All modes retained.
        for period in (4, 8, 12):
            images = []
            for coarse_index in range(period):
                for alias in range(total):
                    images.append((2 * coarse_index + 1
                                   + 2 * period * alias)
                                  % (2 * period * total))
                    thermal_cases += 1
            check(sorted(images) == list(range(1, 2 * period * total, 2)),
                  ("complete shifted thermal aliases", ratios, period))
        records.append({"ratios": list(ratios), "total_ratio": total,
                        "contact": str(contact),
                        "four_dimensional_alias_count_from_tensor_product": total ** 4})

    by_calendar = {tuple(row["ratios"]): row["contact"] for row in records}
    check(by_calendar[(3, 5)] == "4/15", "ordered contact 3,5")
    check(by_calendar[(5, 3)] == "2/5", "ordered contact 5,3")
    check(by_calendar[(3, 5)] != by_calendar[(5, 3)],
          "negative control: total ratio alone does not specify contact")
    check(Fraction(by_calendar[(3, 5)]) != Fraction(1, 15),
          "negative control: repeated kernel is not direct ratio-15 kernel")
    return {"calendars": records, "centered_digits": digits_checked,
            "ordered_filter_pairs": filter_pair_checks,
            "complete_thermal_mode_alias_pairs": thermal_cases,
            "negative_controls": 2}


def exact_recursion_bounds():
    check(6 * 2916 ** 2 == 51018336, "quadratic recurrence coefficient")
    check(24 * 2916 + 48 * 2916 ** 2 + 1 == 408216673,
          "link plus complete quadratic-residual coefficient")
    check(408216673 < 9 * (51018336 - 1) == 459165015,
          "strict geometric reserve")
    check(Fraction(2, 9 * 3 * 3 ** 3 * (3 ** 2 - 1))
          == Fraction(1, 2916), "ratio-three rational free margin")
    check(Fraction(1, 145800) < Fraction(1, 4),
          "coarse-curvature exclusion")
    checks = 0
    for depth in range(13):
        total_budget = Fraction(1, 5832 * 51018336 ** depth)
        for split in (Fraction(0), Fraction(1, 5),
                      Fraction(1, 2), Fraction(4, 5), Fraction(1)):
            for mass_sign in (-1, 1):
                mass = mass_sign * split * total_budget
                epsilon = (1 - split) * total_budget / 25
                error = abs(mass) + 8 * epsilon
                for stage in range(depth + 1):
                    check(error + 8 * epsilon <= Fraction(1, 5832),
                          ("actual admission envelope", depth, split,
                           mass_sign, stage))
                    check(error + 8 * epsilon
                          <= 51018336 ** stage * (abs(mass) + 25 * epsilon),
                          ("expanded finite recurrence", depth, stage))
                    checks += 2
                    if stage < depth:
                        error = 51018336 * error + 408216673 * epsilon
    return {"depths_checked": list(range(13)),
            "signed_mass_splits": 10, "rational_inequalities": checks,
            "recurrence_coefficient": 51018336,
            "link_and_residual_coefficient": 408216673,
            "strict_reserve_difference": 459165015 - 408216673,
            "uniform_fluctuation_inverse_bound_on_admitted_tube": 5832}


def pauli_and_charge():
    pauli = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1)]
    gamma = [sp.kronecker_product(pauli[2], sp.eye(2))]
    gamma += [-sp.kronecker_product(pauli[1], sigma) for sigma in pauli]
    charge = sp.kronecker_product(pauli[0], sp.I * pauli[1])
    return pauli, gamma, charge


def rational_link():
    pauli, _, _ = pauli_and_charge()
    epsilon = sp.symbols("epsilon", real=True, positive=True)
    link = ((1 - epsilon ** 2 / 64) * sp.eye(2)
            + sp.I * epsilon / 4 * pauli[2]) / (1 + epsilon ** 2 / 64)
    entries = zero_matrix(link.H * link - sp.eye(2), "SU(2) unitarity")
    check(sp.cancel(link.det() - 1) == 0, "SU(2) determinant")
    adjoint = sp.Matrix(3, 3, lambda a, b:
                        sp.cancel(sp.trace(pauli[a] * link * pauli[b]
                                           * link.H) / 2))
    entries += zero_matrix(adjoint.T * adjoint - sp.eye(3),
                           "adjoint orthogonality")
    entries += zero_matrix(
        (adjoint - sp.eye(3)).T * (adjoint - sp.eye(3))
        - sp.diag((epsilon / 2 / (1 + epsilon ** 2 / 64)) ** 2,
                  (epsilon / 2 / (1 + epsilon ** 2 / 64)) ** 2, 0),
        "exact squared adjoint error")
    check(adjoint[0, 1] != 0, "nonflat one-link family")
    # The previous half-angle confusion is retained as a negative control.
    wrong_link = ((sp.eye(2) + sp.I * epsilon / 8 * pauli[2])
                  / sp.sqrt(1 + epsilon ** 2 / 64))
    wrong_adjoint = sp.Matrix(3, 3, lambda a, b:
                              sp.simplify(sp.trace(
                                  pauli[a] * wrong_link
                                  * pauli[b] * wrong_link.H) / 2))
    wrong_error_squared = sp.cancel(
        ((wrong_adjoint - sp.eye(3)).T
         * (wrong_adjoint - sp.eye(3)))[0, 0])
    check(sp.cancel(wrong_error_squared
                    - (epsilon / 2 / (1 + epsilon ** 2 / 64)) ** 2) != 0,
          "negative control: distinguish Cayley and half-angle links")
    return {"exact_matrix_entries": entries, "determinant_checks": 1,
            "nonflat_check": True, "half_angle_negative_control": True}


def noncommuting_matrix_identities():
    _, gamma, charge = pauli_and_charge()
    rotate_x = sp.Matrix([[1, 0, 0],
                          [0, sp.Rational(3, 5), -sp.Rational(4, 5)],
                          [0, sp.Rational(4, 5), sp.Rational(3, 5)]])
    rotate_y = sp.Matrix([[sp.Rational(5, 13), 0, sp.Rational(12, 13)],
                          [0, 1, 0],
                          [-sp.Rational(12, 13), 0, sp.Rational(5, 13)]])
    check(rotate_x * rotate_y != rotate_y * rotate_x,
          "noncommuting exact color control")
    charge12 = sp.kronecker_product(sp.eye(3), charge)
    identity12 = sp.eye(12)

    # An exact one-fiber Wilson spin/color witness.  Its 12 coordinates
    # are all retained, but this is NOT a fitting four-dimensional torus.
    def dirac(first_transport):
        transports = [-sp.eye(3), first_transport, rotate_y, sp.eye(3)]
        value = sp.Rational(41, 10) * identity12
        for index, transport in enumerate(transports):
            value -= (sp.kronecker_product(transport, sp.eye(4) - gamma[index])
                      + sp.kronecker_product(transport.T,
                                             sp.eye(4) + gamma[index])) / 2
        return value

    original = dirac(sp.eye(3))
    changed = dirac(rotate_x)
    block0 = identity12
    block = sp.kronecker_product((sp.eye(3) + rotate_x) / 2, sp.eye(4))
    fluctuation0 = original + block0.T * block0
    fluctuation = changed + block.T * block
    inverse0 = fluctuation0.inv()
    inverse = fluctuation.inv()
    checked = 0
    checked += zero_matrix(charge12 * original
                           + (charge12 * original).T, "original Majorana skew")
    checked += zero_matrix(charge12 * changed
                           + (charge12 * changed).T, "changed Majorana skew")
    checked += zero_matrix(inverse - inverse0
                           + inverse * (fluctuation - fluctuation0) * inverse0,
                           "ordered inverse identity")
    checked += zero_matrix(
        block * inverse0 * block.T - block0 * inverse0 * block0.T
        - (block - block0) * inverse0 * block.T
        - block0 * inverse0 * (block.T - block0.T),
        "outer-block replacement with matrix order")
    checked += zero_matrix(
        block * inverse * block.T - block0 * inverse0 * block0.T
        - (block - block0) * inverse0 * block.T
        - block0 * inverse0 * (block.T - block0.T)
        - block * (inverse - inverse0) * block.T,
        "complete Schur difference")
    checked += zero_matrix(
        changed.H * (changed.inv() + changed.inv().H) * changed / 2
        - (changed + changed.H) / 2,
        "Hermitian-part inverse identity without normality")
    check(changed * changed.H != changed.H * changed,
          "nonnormal Dirac witness")
    check(block * (inverse - inverse0) * block.T != sp.zeros(12),
          "negative control: inverse-response term cannot be omitted")
    check(inverse * (fluctuation - fluctuation0) * inverse0
          != inverse0 * inverse * (fluctuation - fluctuation0),
          "negative control: factors cannot be reordered")
    return {"dimension": 12, "exact_matrix_entries": checked,
            "noncommuting_color": True, "nonnormal_dirac": True,
            "negative_controls": 2,
            "scope": "finite algebra only; not an October lattice specimen"}


def main():
    result = {
        "task": "cliff40-03",
        "issue": 137,
        "operator": "Li Botao",
        "author": "ChatGPT GPT-6 Astra Pro /root/gap137",
        "base_commit": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "arithmetic": "integers, exact rational and rational-complex symbolic algebra",
        "mixed_ratio_checks": centered_digits_and_contacts(),
        "recursion_checks": exact_recursion_bounds(),
        "rational_curved_link_checks": rational_link(),
        "noncommuting_matrix_checks": noncommuting_matrix_identities(),
        "source_hashes": {
            name: sha256((HERE / name).read_bytes()).hexdigest()
            for name in ("admitted_curved_history.md", "verify_admitted_history.py",
                         "source_registry.json")},
        "lean": {"new_declarations": [], "build_run": False},
        "scientific_scope":
            "Finite checks only. The analytic uniformities are the written "
            "proof. No physical conditional-gauge admission or score change.",
        "result": "pass"
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
