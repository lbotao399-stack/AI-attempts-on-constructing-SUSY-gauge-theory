#!/usr/bin/env python3
"""Exact finite receipts for all_source_first_lift_envelope.md.

This is a finite algebra and integer-budget check, not a uniformity proof.
It needs only Python's standard library and makes no network requests.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json


@dataclass(frozen=True)
class Qsqrt3:
    rational: Fraction = Fraction(0)
    radical: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "rational", Fraction(self.rational))
        object.__setattr__(self, "radical", Fraction(self.radical))

    @staticmethod
    def coerce(other):
        return other if isinstance(other, Qsqrt3) else Qsqrt3(Fraction(other))

    def __add__(self, other):
        other = self.coerce(other)
        return Qsqrt3(self.rational + other.rational,
                      self.radical + other.radical)

    __radd__ = __add__

    def __neg__(self):
        return Qsqrt3(-self.rational, -self.radical)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __mul__(self, other):
        other = self.coerce(other)
        return Qsqrt3(
            self.rational * other.rational + 3 * self.radical * other.radical,
            self.rational * other.radical + self.radical * other.rational)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        norm = other.rational**2 - 3 * other.radical**2
        assert norm
        return self * Qsqrt3(other.rational / norm, -other.radical / norm)

    def __bool__(self):
        return bool(self.rational or self.radical)


ZERO = Qsqrt3()
ONE = Qsqrt3(1)
SQRT3 = Qsqrt3(0, 1)


def add(*polynomials):
    out = {}
    for polynomial in polynomials:
        for mask, coefficient in polynomial.items():
            out[mask] = out.get(mask, ZERO) + coefficient
    return {mask: coefficient for mask, coefficient in out.items() if coefficient}


def scale(polynomial, scalar):
    return {mask: coefficient * scalar for mask, coefficient in polynomial.items()
            if coefficient * scalar}


def generator(index):
    return {1 << index: ONE}


def wedge(left, right):
    out = {}
    for left_mask, left_coefficient in left.items():
        for right_mask, right_coefficient in right.items():
            if left_mask & right_mask:
                continue
            inversions = sum((right_mask & ((1 << index) - 1)).bit_count()
                             for index in range(left_mask.bit_length())
                             if left_mask & (1 << index))
            mask = left_mask | right_mask
            coefficient = left_coefficient * right_coefficient
            if inversions % 2:
                coefficient = -coefficient
            out[mask] = out.get(mask, ZERO) + coefficient
    return {mask: coefficient for mask, coefficient in out.items() if coefficient}


def exterior_exp(polynomial, generator_count):
    out = {0: ONE}
    term = {0: ONE}
    for degree in range(1, generator_count + 1):
        term = scale(wedge(term, polynomial), Fraction(1, degree))
        if not term:
            return out
        out = add(out, term)
    assert not wedge(term, polynomial), "Expected a nilpotent exponent"
    return out


def integrate_last(polynomial, first_index, count):
    full = ((1 << count) - 1) << first_index
    return {mask ^ full: coefficient for mask, coefficient in polynomial.items()
            if mask & full == full}


def integrate_first_even(polynomial, count):
    assert count % 2 == 0
    full = (1 << count) - 1
    return {(mask ^ full) >> count: coefficient
            for mask, coefficient in polynomial.items() if mask & full == full}


def matrix_product(left, right):
    return [[sum((left[i][k] * right[k][j] for k in range(len(right))),
                 Fraction(0))
             for j in range(len(right[0]))]
            for i in range(len(left))]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def identity(size):
    return [[Fraction(i == j) for j in range(size)] for i in range(size)]


def check_complete_fixture(d1, d2):
    # All generators: two retained, four original source tags, four fine fields.
    # Six even charge-pair factors give all 12 coordinates of every fixture site.
    chi = [generator(index) for index in range(2)]
    eta = [generator(2 + index) for index in range(4)]
    lam = [generator(6 + index) for index in range(4)]
    q = [Fraction(3, 5), Fraction(4, 5)]
    assert sum(value**2 for value in q) == 1

    physical_action = add(scale(wedge(lam[0], lam[1]), d1),
                          scale(wedge(lam[2], lam[3]), d2))
    original_sources = add(*(wedge(eta[index], lam[index])
                             for index in range(4)))
    mean = [scale(add(scale(lam[index], q[0]),
                      scale(lam[2 + index], q[1])), ONE / SQRT3)
            for index in range(2)]
    centered = [add(chi[index], scale(mean[index], -1))
                for index in range(2)]
    kernel_action = scale(wedge(centered[0], centered[1]), 3)
    direct = scale(integrate_last(
        exterior_exp(add(physical_action, original_sources, kernel_action), 10),
        6, 4), Fraction(1, 3))

    lifted = [[d1 + q[0]**2, q[0] * q[1]],
              [q[0] * q[1], d2 + q[1]**2]]
    determinant = lifted[0][0] * lifted[1][1] - lifted[0][1]**2
    assert determinant > 0
    inverse = [[lifted[1][1] / determinant, -lifted[0][1] / determinant],
               [-lifted[1][0] / determinant, lifted[0][0] / determinant]]
    inverse_q = [sum(inverse[site][other] * q[other] for other in range(2))
                 for site in range(2)]
    retained = 1 - sum(q[site] * inverse_q[site] for site in range(2))

    retained_action = scale(wedge(chi[0], chi[1]), 3 * retained)
    mixed_action = add(*(scale(wedge(eta[2 * site + component], chi[component]),
                              SQRT3 * inverse_q[site])
                         for site in range(2) for component in range(2)))
    charge_inverse = [[Fraction(0), Fraction(-1)],
                      [Fraction(1), Fraction(0)]]
    contact_action = add(*(scale(wedge(eta[i], eta[j]),
                                inverse[i // 2][j // 2]
                                * charge_inverse[i % 2][j % 2])
                           for i in range(4) for j in range(i + 1, 4)))
    completed = scale(exterior_exp(add(retained_action, mixed_action,
                                      contact_action), 6), determinant / 3)
    assert direct == completed, "Complete sourced square completion failed"

    original = integrate_last(exterior_exp(add(physical_action,
                                               original_sources), 10), 6, 4)
    original = {mask >> 2: coefficient for mask, coefficient in original.items()}
    unblocked = integrate_first_even(direct, 2)
    assert unblocked == original, "Normalized retained integration failed"

    saturated_fine_sources = ((1 << 4) - 1) << 2
    assert direct[saturated_fine_sources] == Qsqrt3(Fraction(1, 3))
    assert direct[saturated_fine_sources | 3] == ONE
    assert original[(1 << 4) - 1] == ONE
    assert original.get(0, ZERO) == Qsqrt3(d1 * d2)

    # These negative controls must disagree as full exterior polynomials.
    assert scale(completed, 3) != direct, "Omitted scalar was not detected"
    reversed_contact = scale(exterior_exp(add(
        retained_action, mixed_action, scale(contact_action, -1)), 6),
        determinant / 3)
    reversed_mixed = scale(exterior_exp(add(
        retained_action, scale(mixed_action, -1), contact_action), 6),
        determinant / 3)
    assert reversed_contact != direct, "Wrong contact sign was not detected"
    assert reversed_mixed != direct, "Wrong mixed sign was not detected"

    # Reordering full charge pairs only moves even blocks across even blocks.
    # Thus six equalities above give the full 12-coordinate-per-site polynomial.
    assert Fraction(1, 3)**6 == Fraction(1, 3**6)
    assert (Fraction(1, 3) * 3)**6 == 1
    return {
        "d1": str(d1), "d2": str(d2),
        "original_vacuum_per_charge_pair": str(d1 * d2),
        "original_vacuum_all_twelve_coordinates_per_site": str((d1 * d2)**6),
        "complete_external_coefficients_checked_per_charge_pair": 64,
        "nonzero_coefficients_per_charge_pair": len(direct),
        "all_charge_pairs": 6,
        "fine_coordinates": 24,
        "retained_coordinates": 12,
        "original_fine_source_tags": 24,
        "full_tensor_polynomial_dimension_by_exact_factorization": 64**6,
        "negative_controls_detected": 3,
    }


def rotation(axis, sign):
    out = identity(3)
    remaining = [index for index in range(3) if index != axis]
    first, second = remaining
    out[first][first] = out[second][second] = Fraction(3, 5)
    out[first][second] = Fraction(-4 * sign, 5)
    out[second][first] = Fraction(4 * sign, 5)
    assert matrix_product(out, transpose(out)) == identity(3)
    return out


def check_full_physical_cell():
    transports = []
    path_lengths = []
    for site in product(range(3), repeat=4):
        position = [0, 0, 0, 0]
        path = identity(3)
        length = 0
        for direction in range(4):
            for _ in range(site[direction]):
                # Every link is an exact, noncommuting real SO(3) rotation.
                key = sum((axis + 1) * position[axis] for axis in range(4))
                link = rotation((direction + key) % 3, 1 if key % 2 else -1)
                path = matrix_product(path, link)
                position[direction] += 1
                length += 1
        transport = transpose(path)
        assert matrix_product(transport, transpose(transport)) == identity(3)
        transports.append(transport)
        path_lengths.append(length)
    assert len(transports) == 81
    assert max(path_lengths) == 8
    gram = [[sum(matrix_product(transport, transpose(transport))[i][j]
                 for transport in transports) / 81
             for j in range(3)] for i in range(3)]
    assert gram == identity(3)
    # Q = 1_spin tensor Q_color. This identity verifies every spin/color entry.
    full_gram = [[Fraction(spin_i == spin_j) * gram[color_i][color_j]
                  for spin_j in range(4) for color_j in range(3)]
                 for spin_i in range(4) for color_i in range(3)]
    assert full_gram == identity(12)
    charge_spin = [[Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
                   [Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
                   [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
                   [Fraction(0), Fraction(0), Fraction(-1), Fraction(0)]]
    charge_inverse = [[-charge_spin[spin_i][spin_j] * Fraction(color_i == color_j)
                       for spin_j in range(4) for color_j in range(3)]
                      for spin_i in range(4) for color_i in range(3)]
    transported_charge = [
        [-charge_spin[spin_i][spin_j] * gram[color_i][color_j]
         for spin_j in range(4) for color_j in range(3)]
        for spin_i in range(4) for color_i in range(3)]
    assert transported_charge == charge_inverse
    assert Fraction(81, 9**2) == 1
    assert (ONE / (9 * SQRT3)) == (3 * SQRT3 / 81)
    return {"cell_sites": 81, "fine_coordinates": 972,
            "retained_coordinates": 12, "maximum_tree_path": 8,
            "QQ_transpose": "identity_12",
            "charge_compatibility": "exact"}


def check_integer_budgets():
    assert 321**2 - 102969 == 72
    assert (Fraction(159) - Fraction(3, 2)) * (159 - 156) - 468 == Fraction(9, 2)
    assert Fraction(49, 128) + Fraction(70, 99) - 1 - Fraction(14, 156) == \
        Fraction(23, 164736)
    rho = Fraction(1, 2**48)
    assert 8 * rho <= Fraction(1, 8)
    assert 112 + 64 * rho <= 120
    assert Fraction(120, 256) * rho <= Fraction(1, 2**10)
    assert 512 + Fraction(7, 16) * Fraction(15, 32) * 2**20 == 215552
    assert 215552 < 2**18
    assert 107776 < 2**17
    assert (1 + rho)**8 - 1 <= 255 * rho
    assert 510 + 65025 * rho < 511
    assert 107776 + 511 < 2**18
    assert 156 * 2**18 * rho < Fraction(1, 2)
    assert 156 * 312 < 2**16
    assert 2**40 * rho < 1
    assert Fraction(1, 624) > Fraction(3, 2**11)
    assert 2**17 * rho <= Fraction(1, 2**11)

    # First original Lemma B application: full initial sign.
    assert 12 + 192 == 204
    assert 2 + Fraction(204**2, 256) < 2**9
    assert ((2 * (2**20 * (2**30 - 1)) + 1)**4) <= 2**208
    assert Fraction(2**208, 2**216) <= Fraction(1, 2**8)
    assert 9 - 2**25 <= -12
    assert 213 - 2**9 <= -3
    assert 20 + 9 * 2**20 - 2**24 <= -3
    assert 2 + Fraction(4, 3) * (Fraction(1, 4) + 2**234) <= 2**236
    assert Fraction(204, 16) * 2**236 <= 2**240

    # Full physical root-tree pieces and second Lemma B application.
    assert Fraction(972 * 2, 9) == 216
    assert Fraction(12 * 2, 9) == Fraction(8, 3)
    assert 432 < 2**9
    assert ((2 * (2**24 * (2**260 - 1)) + 1)**4) <= 2**1144
    assert Fraction(2**1144, 2**1152) <= Fraction(1, 2**8)
    assert 250 - 2**44 <= -12
    assert 1149 - 2**13 <= -3
    assert 24 + 250 * 2**24 - 2**43 <= -3
    assert 2 + Fraction(4, 3) * (Fraction(1, 4) + 2**1174) <= 2**1176
    assert Fraction(1, 2) * 2**1176 == 2**1175
    assert 384 * 16 <= 2**13
    assert 13 + 4 * 1153 == 4625
    assert 4 + 4625 + 1175 == 5804
    assert 6 * (2 + 2**18 * 2**1175) <= 2**1197
    assert 2 * 2**1175 * 2**9 <= 2**1185
    assert 2**1197 + 2**1185 <= 2**1198
    assert 1198 + 5 + 4625 == 5828
    return {"joint_real_bound": 159, "joint_complex_bound": 160,
            "independent_link_radius": "2^-48",
            "sign_polymer_norm": "2^240", "sign_polymer_rate": "2^-216",
            "inverse_and_half_log_norm": "2^1175",
            "inverse_and_half_log_rate": "2^-1152",
            "scalar_anchored_norm_with_kernel_constant": "2^5805",
            "joint_polymer_norm": "2^1198",
            "joint_derivative_anchored_norm_without_chart_factor": "2^5828"}


def main():
    fixtures = [check_complete_fixture(Fraction(0), Fraction(1)),
                check_complete_fixture(Fraction(1, 7), Fraction(4, 9)),
                check_complete_fixture(Fraction(1), Fraction(1))]
    result = {"status": "PASS",
              "arithmetic": "exact Fraction and Q(sqrt(3))",
              "fixture_checks": fixtures,
              "physical_cell": check_full_physical_cell(),
              "integer_budgets": check_integer_budgets(),
              "scope": "finite identities and integer budgets only; "
                       "analytic uniformity is proved in the companion note"}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

