#!/usr/bin/env python3
"""Exact full-Fock obstruction to a transfer-symmetry Ward-sign inference.

This is an auxiliary finite fermionic transfer, not the interacting Wilson
theory. Every one of the 64 Fock states and all 12 Majorana generators remain.
Arithmetic uses fractions.Fraction only. Author: GPT-6 Astra Pro, mass agent.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
PROOF = HERE / "symmetry_complete_ward_counterexample.md"
CERTIFICATE = HERE / "symmetry_complete_ward_certificate.json"
SIZE = 64
IDENTITY = {(i, i): F(1) for i in range(SIZE)}
CHARGE = [
    [0, 0, 0, 1],
    [0, 0, -1, 0],
    [0, 1, 0, 0],
    [-1, 0, 0, 0],
]
GAMMA0 = [1, 1, -1, -1]
MAJORANA = [
    [CHARGE[i][j] * GAMMA0[j] for j in range(4)] for i in range(4)
]
# The full time reflection is i times this real matrix.
REFLECTION_REAL = [
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [-1, 0, 0, 0],
    [0, -1, 0, 0],
]
COUNTS = {}


def record(label, amount=1):
    COUNTS[label] = COUNTS.get(label, 0) + amount


def clean(matrix):
    return {entry: value for entry, value in matrix.items() if value}


def scale(matrix, scalar):
    return clean({entry: value * scalar for entry, value in matrix.items()})


def add(*matrices):
    result = {}
    for matrix in matrices:
        for entry, value in matrix.items():
            result[entry] = result.get(entry, F(0)) + value
    return clean(result)


def multiply(left, right):
    rows = {}
    for (k, j), value in right.items():
        rows.setdefault(k, []).append((j, value))
    result = {}
    for (i, k), value in left.items():
        for j, other in rows.get(k, []):
            result[i, j] = result.get((i, j), F(0)) + value * other
    return clean(result)


def transpose(matrix):
    return {(j, i): value for (i, j), value in matrix.items()}


def anticommutator(left, right):
    return add(multiply(left, right), multiply(right, left))


def commutator(left, right):
    return add(multiply(left, right), scale(multiply(right, left), -1))


def spin_multiply(left, right):
    return [
        [
            sum((left[i][k] * right[k][j] for k in range(4)), F(0))
            for j in range(4)
        ]
        for i in range(4)
    ]


def spin_transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def spin_scale(matrix, scalar):
    return [[scalar * value for value in row] for row in matrix]


def spin_subtract(left, right):
    return [[x - y for x, y in zip(a, b)] for a, b in zip(left, right)]


def spin_apply(matrix, fields):
    return [
        add(*(scale(fields[j], matrix[i][j]) for j in range(4)))
        for i in range(4)
    ]


def gamma0_apply(fields):
    return [scale(fields[i], GAMMA0[i]) for i in range(4)]


def annihilation(mode):
    return {
        (column ^ (1 << mode), column):
        F((-1) ** ((column & ((1 << mode) - 1)).bit_count()))
        for column in range(SIZE) if (column >> mode) & 1
    }


CANONICAL_ROWS = [annihilation(mode) for mode in range(6)]
CREATION_ROWS = [transpose(row) for row in CANONICAL_ROWS]
SPINORS = [
    [
        scale(CREATION_ROWS[2 * family + 1], -1),
        CREATION_ROWS[2 * family],
        CANONICAL_ROWS[2 * family],
        CANONICAL_ROWS[2 * family + 1],
    ]
    for family in range(3)
]
ALL_SOURCE_ROWS = [row for spinor in SPINORS for row in spinor]


def source_combine(weights):
    return [
        add(*(scale(SPINORS[r][a], weights[r]) for r in range(3)))
        for a in range(4)
    ]


def occupation(mask, family):
    return ((mask >> (2 * family)) & 3).bit_count()


def transfer(mass):
    result = []
    logarithmic_derivative = []
    for mask in range(SIZE):
        holes_first = 4 - occupation(mask, 0) - occupation(mask, 2)
        holes_middle = 2 - occupation(mask, 1)
        result.append(
            (2 + mass) ** holes_first * (4 + mass) ** holes_middle / 256
        )
        logarithmic_derivative.append(
            F(holes_first) / (2 + mass) + F(holes_middle) / (4 + mass)
        )
    return result, logarithmic_derivative


class Thermal:
    def __init__(self, mass, period):
        self.mass = mass
        self.period = period
        self.transfer, self.relative_derivative = transfer(mass)
        self.powers = [
            [value ** power for value in self.transfer]
            for power in range(period + 1)
        ]
        self.partition = sum(self.powers[period], F(0))
        self.partition_derivative = period * sum(
            (value * derivative for value, derivative in zip(
                self.powers[period], self.relative_derivative
            )),
            F(0),
        )
        exact_partition = (
            (1 + (2 + mass) ** period) ** 4
            * (1 + (4 + mass) ** period) ** 2
            / F(256) ** period
        )
        assert self.partition == exact_partition > 0
        record("complete_partition_identities")

    def pair(self, left, right, time, derivative=False):
        total = F(0)
        for (r, s), value in left.items():
            other = right.get((s, r), F(0))
            if not other:
                continue
            term = (
                self.powers[self.period - time][r]
                * self.powers[time][s] * value * other
            )
            if derivative:
                term *= (
                    (self.period - time) * self.relative_derivative[r]
                    + time * self.relative_derivative[s]
                    - self.partition_derivative / self.partition
                )
            total += term
        return total / self.partition

    def matrix(self, left, right, time, derivative=False):
        return [
            [self.pair(a, b, time, derivative) for b in right]
            for a in left
        ]

    def marked(self, row):
        return {
            (r, s): self.transfer[r] * value * self.transfer[s]
            for (r, s), value in row.items()
        }

    def strip_pair(self, left, right, time):
        first, second = self.marked(left), self.marked(right)
        return sum(
            (
                self.powers[self.period - time - 2][r]
                * self.powers[time - 2][s] * value
                * second.get((s, r), F(0))
                for (r, s), value in first.items()
            ),
            F(0),
        ) / self.partition

    def strip_difference(self, left, right, time):
        first, second = self.marked(left), self.marked(right)
        return sum(
            (
                self.powers[self.period - time - 3][r]
                * self.powers[time - 3][s]
                * (self.transfer[s] ** 2 - self.transfer[r] ** 2)
                * value * second.get((s, r), F(0))
                for (r, s), value in first.items()
            ),
            F(0),
        ) / (2 * self.partition)


def ell(matrix, which):
    return sum(
        (
            CHARGE[i][j] * (GAMMA0[j] if which == 2 else 1)
            * matrix[j][i]
            for i in range(4) for j in range(4)
        ),
        F(0),
    )


def six_amplitudes(state, middle, time, derivative=False):
    full = source_combine([F(1), F(1), F(1)])
    electric = source_combine([F(1, 3), middle, F(1, 3)])
    tensor = gamma0_apply(electric)
    supercurrent = gamma0_apply(
        [add(full[a], scale(electric[a], -2)) for a in range(4)]
    )
    values = {}
    for label, fields in [
        ("c", full), ("tau", tensor), ("s", supercurrent)
    ]:
        for which in (1, 2):
            if label == "c":
                value = ell(state.matrix(fields, full, time, derivative), which)
            else:
                value = (
                    ell(state.matrix(fields, full, time + 1, derivative), which)
                    - ell(state.matrix(fields, full, time - 1, derivative), which)
                ) / 2
            values[label + str(which)] = value
    return values


def determinants(values):
    return (
        values["c1"] * values["tau2"] - values["c2"] * values["tau1"],
        values["s2"] * values["tau1"] - values["s1"] * values["tau2"],
    )


def closed_six_amplitudes(mass, middle, period, time, derivative=False):
    """Independent closed thermal spinor formula, including its mass mark."""
    def traces(at):
        spinor_pairs = []
        for base in [2 + mass, 4 + mass]:
            forward = base ** (period - at) / (1 + base ** period)
            backward = base ** at / (1 + base ** period)
            if derivative:
                forward *= (
                    F(period - at) / base
                    - period * base ** (period - 1) / (1 + base ** period)
                )
                backward *= (
                    F(at) / base
                    - period * base ** (period - 1) / (1 + base ** period)
                )
            spinor_pairs.append([backward - forward, backward + forward])
        first, second = spinor_pairs
        return (
            [2 * (2 * first[i] + second[i]) for i in range(2)],
            [2 * (F(2, 3) * first[i] + middle * second[i]) for i in range(2)],
        )

    current, _ = traces(time)
    plus, electric_plus = traces(time + 1)
    minus, electric_minus = traces(time - 1)
    tau = [
        (electric_plus[1] - electric_minus[1]) / 2,
        (electric_plus[0] - electric_minus[0]) / 2,
    ]
    return {
        "c1": current[0],
        "c2": current[1],
        "tau1": tau[0],
        "tau2": tau[1],
        "s1": (plus[1] - minus[1]) / 2 - 2 * tau[0],
        "s2": (plus[0] - minus[0]) / 2 - 2 * tau[1],
    }


def full_algebra_checks():
    for i in range(6):
        for j in range(6):
            assert anticommutator(
                CANONICAL_ROWS[i], CREATION_ROWS[j]
            ) == (IDENTITY if i == j else {})
            assert not anticommutator(CANONICAL_ROWS[i], CANONICAL_ROWS[j])
            record("canonical_anticommutator_identities", 2)
    for r in range(3):
        for a in range(4):
            assert transpose(SPINORS[r][a]) == add(
                *(scale(SPINORS[r][b], MAJORANA[b][a]) for b in range(4))
            )
            record("majorana_adjoint_identities")
            for (row, column), coefficient in SPINORS[r][a].items():
                assert coefficient
                assert (
                    (row.bit_count() - column.bit_count()) % 4
                    == (1 if a < 2 else 3)
                )
                record("literal_parity_matrix_entries")
            for s in range(3):
                for b in range(4):
                    assert anticommutator(SPINORS[r][a], SPINORS[s][b]) == (
                        scale(IDENTITY, MAJORANA[a][b]) if r == s else {}
                    )
                    assert anticommutator(
                        SPINORS[r][a], transpose(SPINORS[s][b])
                    ) == (IDENTITY if (r, a) == (s, b) else {})
                    record("complete_twelve_generator_identities", 2)

    # These three traceless matrices span the complexified rotation algebra.
    # The third is i sigma_2, which is real; no floating complex values occur.
    for sigma in [
        [[0, 1], [1, 0]],
        [[1, 0], [0, -1]],
        [[0, 1], [-1, 0]],
    ]:
        generator = add(
            *(
                scale(
                    multiply(CREATION_ROWS[2 * r + i], CANONICAL_ROWS[2 * r + j]),
                    F(sigma[i][j], 2),
                )
                for r in range(3) for i in range(2) for j in range(2)
            )
        )
        for spinor in SPINORS:
            for a in range(4):
                expected = add(
                    *(
                        scale(spinor[(a // 2) * 2 + b], -F(sigma[a % 2][b], 2))
                        for b in range(2)
                    )
                )
                assert commutator(generator, spinor[a]) == expected
                record("full_spinor_rotation_generator_identities")
        values, _ = transfer(F(2, 5))
        diagonal = {(i, i): value for i, value in enumerate(values)}
        assert not commutator(generator, diagonal)
        record("rotation_transfer_commutators")

    gamma0 = [[GAMMA0[i] * int(i == j) for j in range(4)] for i in range(4)]
    assert spin_scale(spin_multiply(
        spin_multiply(gamma0, CHARGE), gamma0
    ), -1) == CHARGE
    assert spin_scale(spin_multiply(
        spin_multiply(spin_transpose(REFLECTION_REAL), CHARGE),
        REFLECTION_REAL,
    ), -1) == CHARGE
    assert spin_scale(spin_multiply(
        spin_multiply(spin_transpose(REFLECTION_REAL), MAJORANA),
        REFLECTION_REAL,
    ), -1) == spin_scale(MAJORANA, -1)
    record("charge_parity_reflection_congruences", 3)


def complete_source_polynomial(state):
    # Literal ordered moments of every subset of the full 12-source family.
    # Their common orientation is the order in ALL_SOURCE_ROWS.
    products = {0: IDENTITY}
    moments = [F(1)]
    for subset in range(1, 1 << 12):
        highest = subset.bit_length() - 1
        products[subset] = multiply(
            products[subset ^ (1 << highest)], ALL_SOURCE_ROWS[highest]
        )
        moments.append(
            sum(
                (
                    state.powers[state.period][i] * value
                    for (i, j), value in products[subset].items() if i == j
                ),
                F(0),
            ) / state.partition
        )
    pair = [
        [state.pair(a, b, 0) for b in ALL_SOURCE_ROWS]
        for a in ALL_SOURCE_ROWS
    ]

    @lru_cache(None)
    def wick(subset):
        if not subset:
            return F(1)
        if subset.bit_count() % 2:
            return F(0)
        first = (subset & -subset).bit_length() - 1
        rest = subset ^ (1 << first)
        answer = F(0)
        position = 0
        for other in range(first + 1, 12):
            if rest & (1 << other):
                answer += (
                    (-1) ** position * pair[first][other]
                    * wick(rest ^ (1 << other))
                )
                position += 1
        return answer

    for subset, literal in enumerate(moments):
        assert literal == wick(subset)
        record("complete_coincident_source_coefficients")
        # The reflected ordered polynomial has a graded reversal and i
        # for each source. For even degree the two overall phases cancel.
        # Odd moments vanish on both sides. All actual source contacts remain.
        reflected_product = IDENTITY
        for index in reversed(range(12)):
            if subset & (1 << index):
                family, spin = divmod(index, 4)
                reflected_row = SPINORS[family][(spin + 2) % 4]
                reflected_product = multiply(
                    reflected_product,
                    scale(reflected_row, 1 if spin < 2 else -1),
                )
        reflected_moment = sum(
            (
                state.powers[state.period][i] * value
                for (i, j), value in reflected_product.items() if i == j
            ),
            F(0),
        ) / state.partition
        assert literal == reflected_moment
        record("complete_coincident_source_reflection_coefficients")
    serialized = json.dumps([str(value) for value in moments], separators=(",", ":"))
    return {
        "mass": str(state.mass),
        "coefficients": len(moments),
        "nonzero_coefficients": sum(bool(value) for value in moments),
        "complete_oriented_coefficient_sha256": hashlib.sha256(
            serialized.encode("utf-8")
        ).hexdigest(),
    }


def contact_checks(middle):
    weights = [
        [F(1, 3), middle, F(1, 3)],
        [F(2, 3), 1 - middle, F(2, 3)],
    ]
    fields = [source_combine(row) for row in weights]
    gram = [
        [sum((a * b for a, b in zip(left, right)), F(0)) for right in weights]
        for left in weights
    ]
    determinant = gram[0][0] * gram[1][1] - gram[0][1] ** 2
    assert determinant == 2 * (middle - F(1, 3)) ** 2 > 0
    assert all(value > 0 for row in gram for value in row)
    for i in range(2):
        for j in range(2):
            for a in range(4):
                for b in range(4):
                    assert anticommutator(fields[i][a], transpose(fields[j][b])) == (
                        scale(IDENTITY, gram[i][j]) if a == b else {}
                    )
                    record("full_electric_magnetic_contact_identities")
    spectral = []
    for family in range(3):
        column = [weights[0][family], weights[1][family]]
        matrix = [[a * b for b in column] for a in column]
        assert matrix[0][0] * matrix[1][1] - matrix[0][1] ** 2 == 0
        assert matrix[0][0] + matrix[1][1] > 0
        assert all(value > 0 for row in matrix for value in row)
        spectral.append([[str(value) for value in row] for row in matrix])
        record("positive_family_spectral_matrices")
    return {
        "gram": [[str(value) for value in row] for row in gram],
        "gram_determinant": str(determinant),
        "individual_family_spectral_matrices": spectral,
    }


def thermal_symmetry_checks(state, middle):
    fields = [
        source_combine([F(1, 3), middle, F(1, 3)]),
        source_combine([F(2, 3), 1 - middle, F(2, 3)]),
    ]
    for left in fields:
        for right in fields:
            at_zero = state.matrix(left, right, 0)
            at_period = state.matrix(left, right, state.period)
            contact = [
                [
                    state.pair(left[a], right[b], 0)
                    + state.pair(right[b], left[a], 0)
                    for b in range(4)
                ]
                for a in range(4)
            ]
            assert [
                [x + y for x, y in zip(a, b)]
                for a, b in zip(at_zero, at_period)
            ] == contact
            record("complete_contact_jump_matrix_entries", 16)
            for time in range(1, state.period):
                actual = state.matrix(left, right, time)
                reflected = state.matrix(left, right, state.period - time)
                reverse = state.matrix(right, left, state.period - time)
                assert actual == spin_transpose(reverse)
                assert actual == spin_multiply(
                    spin_multiply(REFLECTION_REAL, reflected),
                    spin_transpose(REFLECTION_REAL),
                )
                assert actual == [
                    [
                        -GAMMA0[a] * GAMMA0[b] * actual[a][b]
                        for b in range(4)
                    ]
                    for a in range(4)
                ]
                record("majorana_thermal_reflection_parity_matrix_entries", 48)


def exact_case_checks():
    state = Thermal(F(0), 12)
    results = []
    for middle, exact_delta, exact_numerator in [
        (F(1, 15), F(-1966080, 68736258049), F(5898240, 68736258049)),
        (F(2, 15), F(0), F(4423680, 68736258049)),
        (F(1, 5), F(1966080, 68736258049), F(2949120, 68736258049)),
    ]:
        values = six_amplitudes(state, middle, 4)
        assert values == closed_six_amplitudes(F(0), middle, 12, 4)
        record("independent_closed_six_amplitude_identities", 6)
        delta, numerator = determinants(values)
        assert delta == exact_delta
        assert numerator == exact_numerator > 0
        record("literal_six_amplitude_determinants", 2)
        opposite = six_amplitudes(state, middle, 8)
        for name in ("c1", "tau1", "s1"):
            assert opposite[name] == -values[name]
        for name in ("c2", "tau2", "s2"):
            assert opposite[name] == values[name]
        record("original_six_amplitude_reflection_identities", 6)
        full = source_combine([F(1), F(1), F(1)])
        electric = source_combine([F(1, 3), middle, F(1, 3)])
        for left in [full, electric]:
            for a in range(4):
                for b in range(4):
                    for time in (3, 4, 5):
                        assert state.strip_pair(left[a], full[b], time) == (
                            state.pair(left[a], full[b], time)
                        )
                        record("literal_two_step_strip_entries")
                    assert state.strip_difference(left[a], full[b], 4) == (
                        state.pair(left[a], full[b], 5)
                        - state.pair(left[a], full[b], 3)
                    ) / 2
                    record("literal_two_step_commutator_entries")
        thermal_symmetry_checks(state, middle)
        contact = contact_checks(middle)
        results.append({
            "electric_middle_coefficient": str(middle),
            "original_six_amplitudes": {k: str(v) for k, v in values.items()},
            "delta": str(delta),
            "P_over_Z_squared": str(numerator),
            "contact_and_spectrum": contact,
        })
    return state, results


def mass_family_checks():
    results = []
    for mass in [F(-3, 4), F(-1, 2592), F(0), F(1, 2592), F(2, 5)]:
        state = Thermal(mass, 12)
        for value, derivative in zip(state.transfer, state.relative_derivative):
            assert value > 0
            assert 0 <= derivative <= 6 / (1 + mass)
            record("all_state_positive_mass_order_inequalities")
        moments = complete_source_polynomial(state)
        values = six_amplitudes(state, F(2, 15), 4)
        delta, numerator = determinants(values)
        separation = (
            (2 + mass) ** 4 * (4 + mass) ** 8
            - (2 + mass) ** 8 * (4 + mass) ** 4
        ) / ((1 + (2 + mass) ** 12) * (1 + (4 + mass) ** 12))
        assert separation > 0
        energy_difference = (
            F(2, 15) * ((4 + mass) - 1 / (4 + mass)) / 2
            - F(1, 3) * ((2 + mass) - 1 / (2 + mass)) / 2
        )
        factored = (
            -mass * (mass + 3) * (3 * mass + 11)
            / (30 * (mass + 2) * (mass + 4))
        )
        assert energy_difference == factored
        assert delta == 16 * factored * separation
        assert numerator == (
            F(4, 5) * ((2 + mass) - 1 / (2 + mass))
            * ((4 + mass) - 1 / (4 + mass)) * separation
        ) > 0
        if mass:
            assert numerator / delta == (
                -3 * (mass + 1) * (mass + 3) * (mass + 5)
                / (2 * mass * (3 * mass + 11))
            )
            assert delta * mass < 0
            record("exact_nonzero_mass_quotients")
        record("exact_complete_mass_family_determinants", 2)
        results.append({
            "mass": str(mass),
            "delta": str(delta),
            "P_over_Z_squared": str(numerator),
            "source_polynomial": moments,
        })

    state = Thermal(F(0), 12)
    values = six_amplitudes(state, F(2, 15), 4)
    derivatives = six_amplitudes(state, F(2, 15), 4, derivative=True)
    assert derivatives == closed_six_amplitudes(F(0), F(2, 15), 12, 4, True)
    delta_derivative = (
        derivatives["c1"] * values["tau2"] + values["c1"] * derivatives["tau2"]
        - derivatives["c2"] * values["tau1"] - values["c2"] * derivatives["tau1"]
    )
    assert delta_derivative == F(-2162688, 68736258049)
    record("complete_normalized_mass_derivative_identities", 7)

    # Stronger literal operator identity at the singular mass.
    full = source_combine([F(1), F(1), F(1)])
    electric = source_combine([F(1, 3), F(2, 15), F(1, 3)])
    for a in range(4):
        difference = {
            (r, s): value * (
                state.transfer[s] / state.transfer[r]
                - state.transfer[r] / state.transfer[s]
            ) / 2
            for (r, s), value in electric[a].items()
        }
        assert clean(difference) == scale(full[a], F(GAMMA0[a], 4))
        record("complete_singular_mass_operator_identities")
    assert values["tau1"] == values["c1"] / 4
    assert values["tau2"] == values["c2"] / 4
    return {
        "cases": results,
        "zero_mass_full_amplitude_derivatives": {
            k: str(v) for k, v in derivatives.items()
        },
        "zero_mass_delta_derivative": str(delta_derivative),
    }


def separated_period_checks():
    results = []
    for period in (12, 15, 18, 24):
        time = period // 3
        for mass in (F(-1, 2592), F(0), F(1, 2592)):
            state = Thermal(mass, period)
            delta, numerator = determinants(
                six_amplitudes(state, F(2, 15), time)
            )
            separation = (
                (2 + mass) ** time * (4 + mass) ** (period - time)
                - (2 + mass) ** (period - time) * (4 + mass) ** time
            ) / ((1 + (2 + mass) ** period) * (1 + (4 + mass) ** period))
            assert separation > 0
            factored = (
                -mass * (mass + 3) * (3 * mass + 11)
                / (30 * (mass + 2) * (mass + 4))
            )
            assert delta == 16 * factored * separation
            assert numerator == (
                F(4, 5) * ((2 + mass) - 1 / (2 + mass))
                * ((4 + mass) - 1 / (4 + mass)) * separation
            ) > 0
            record("complete_original_separation_period_determinants", 2)
            if mass:
                assert numerator / delta == (
                    -3 * (mass + 1) * (mass + 3) * (mass + 5)
                    / (2 * mass * (3 * mass + 11))
                )
                record("period_independent_exact_quotients")
            results.append({
                "period": period,
                "original_separation": time,
                "mass": str(mass),
                "delta": str(delta),
                "P_over_Z_squared": str(numerator),
            })
    return results


def verify():
    COUNTS.clear()
    full_algebra_checks()
    state, cases = exact_case_checks()
    mass_family = mass_family_checks()
    periods = separated_period_checks()
    return {
        "task": "stage41-physical-20261125",
        "issue": 107,
        "parent_issue": 104,
        "date": "2026-11-25 America/Los_Angeles",
        "author": "ChatGPT, GPT-6 Astra Pro, mass agent",
        "human_operator": "Li Botao",
        "scientific_input": "e381edb5441c9ff0dd4d900a9e31cf32453f075a",
        "original_ward_input": "437bce05fdfb2d49052d14d78b1ffa0555028145",
        "status": "passed",
        "arithmetic": "fractions.Fraction only; no floating point",
        "full_fock_states": SIZE,
        "canonical_complex_modes": 6,
        "majorana_generators": 12,
        "spinor_coordinates_per_family": 4,
        "families_retained": 3,
        "period": 12,
        "original_separation": 4,
        "exact_partition_at_zero_mass": str(state.partition),
        "counts": dict(sorted(COUNTS.items())),
        "three_exact_cases": cases,
        "full_mass_family_checks": mass_family,
        "complete_original_separation_period_checks": periods,
        "proof_sha256": hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": [
            "Auxiliary complete finite positive Fock transfer, with all 64 states.",
            "All 12 source generators, full four-spinor identities, contacts, and all 4096 coincident coefficients are retained.",
            "The checked properties are spatial spinor covariance, parity, Majorana exchange and adjoint identities, thermal reflection, contact/spectral Gram positivity, and positive mass order.",
            "The auxiliary gauge action is the identity on the entire Hilbert space.",
            "No original SU(2) clover, Bianchi, or electric/magnetic dynamical identity is realized by this example.",
            "This refutes a sign or nonvanishing inference from the checked properties alone; it does not refute existence of an original Wilson Ward root.",
            "No milestone completion or score change is certified.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = verify()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert CERTIFICATE.read_text(encoding="utf-8") == encoded
    else:
        CERTIFICATE.write_text(encoded, encoding="utf-8")
    print(json.dumps({
        "status": "passed",
        "certificate": CERTIFICATE.name,
        "full_fock_states": SIZE,
        "majorana_generators": 12,
        "counts": result["counts"],
        "proof_sha256": result["proof_sha256"],
        "verifier_sha256": result["verifier_sha256"],
    }, sort_keys=True))


if __name__ == "__main__":
    main()
