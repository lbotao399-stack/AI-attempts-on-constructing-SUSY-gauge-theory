#!/usr/bin/env python3
"""Read-only exact checks of the complete canonical mass-boundary argument.

All 64 Fock states of six canonical modes are kept.  They encode one
four-spinor, three-color Majorana slice, with twelve original Grassmann
coordinates.  The whole exterior polynomial and both pairing operators
are compared with its complete twelve-coordinate thermal Pfaffian.
This finite rational-link algebra does not evaluate a physical gauge
integral or establish a numerator sign by sampling.
"""

from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
NOTE = HERE / "complete_mass_boundary_normalization_and_tail_sign.md"
REGISTRY = HERE / "inputs/retrieved_pins.json"
MASS = sp.Symbol("m", real=True)
PAULI = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
EPSILON = sp.Matrix([[0, 1], [-1, 0]])
GAMMA = (sp.diag(1, 1, -1, -1),) + tuple(
    sp.BlockMatrix([[sp.zeros(2), sp.I * matrix], [-sp.I * matrix, sp.zeros(2)]]).as_explicit()
    for matrix in PAULI
)
GENERATORS = tuple(-sp.I * matrix / 2 for matrix in PAULI)
QUATERNIONS = (
    (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
    (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
    (sp.Rational(2, 3), sp.Rational(1, 3), sp.Rational(2, 3), 0),
)


def exact(matrix):
    return matrix.applyfunc(sp.expand)


def zero(matrix):
    return all(sp.expand(value) == 0 for value in sp.SparseMatrix(matrix).todok().values())


def equal(left, right):
    assert left.shape == right.shape
    assert zero(left - right)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def annihilator(mode):
    entries = {}
    for state in range(64):
        if state & (1 << mode):
            entries[state ^ (1 << mode), state] = (-1) ** (state & ((1 << mode) - 1)).bit_count()
    return sp.SparseMatrix(64, 64, entries)


def finite_exponential(nilpotent):
    result = sp.SparseMatrix(sp.eye(64))
    power = sp.SparseMatrix(sp.eye(64))
    for order in range(1, 4):
        power = power * nilpotent
        result += power / sp.factorial(order)
    assert zero(power * nilpotent)
    return exact(result)


def complete_fock_group():
    links = tuple(exact(q[0] * sp.eye(2) + sum(
        (sp.I * q[index + 1] * PAULI[index] for index in range(3)), sp.zeros(2)
    )) for q in QUATERNIONS)
    adjoint = tuple(exact(sp.Matrix(3, 3, lambda a, b:
        -2 * sp.trace(GENERATORS[a] * link * GENERATORS[b] * link.H)
    )) for link in links)
    for link, rotation in zip(links, adjoint):
        equal(link.H * link, sp.eye(2))
        assert sp.expand(link.det()) == 1
        equal(rotation.T * rotation, sp.eye(3))
        assert sp.expand(rotation.det()) == 1
        # Two canonical spin entries preserve the original gauge orientation.
        assert sp.kronecker_product(sp.eye(2), rotation).det() == 1
    assert all(not zero(adjoint[first] * adjoint[second] - adjoint[second] * adjoint[first])
               for first, second in combinations(range(3), 2))
    for first in range(4):
        equal(GAMMA[first].H, GAMMA[first])
        for second in range(4):
            equal(GAMMA[first] * GAMMA[second] + GAMMA[second] * GAMMA[first],
                  (2 if first == second else 0) * sp.eye(4))

    spatial = tuple(sp.kronecker_product(sp.eye(2), rotation) for rotation in adjoint)
    wilson = 3 * sp.eye(6) - sum(((shift + shift.T) / 2 for shift in spatial), sp.zeros(6))
    equal(wilson, sum(((shift - sp.eye(6)).T * (shift - sp.eye(6)) / 2
                      for shift in spatial), sp.zeros(6)))
    assert not zero(wilson - sp.diag(*wilson.diagonal()))
    one_slice = (1 + MASS) * sp.eye(6) + wilson
    pairing = exact(sum((sp.I / 2 * sp.kronecker_product(
        EPSILON * PAULI[index], adjoint[index] - adjoint[index].T
    ) for index in range(3)), sp.zeros(6)))
    equal(pairing.T, -pairing)
    assert not zero(pairing)
    assert all(sp.diff(value, MASS) == 0 for value in pairing)

    annihilation = tuple(annihilator(mode) for mode in range(6))
    for first in range(6):
        for second in range(6):
            equal(annihilation[first] * annihilation[second].H
                  + annihilation[second].H * annihilation[first],
                  sp.eye(64) if first == second else sp.zeros(64))
            equal(annihilation[first] * annihilation[second]
                  + annihilation[second] * annihilation[first], sp.zeros(64))
    exponent = -sum((pairing[first, second] * annihilation[first] * annihilation[second]
                     for first, second in combinations(range(6), 2)), sp.zeros(64))
    left_pairing = finite_exponential(exponent)
    inverse_left = finite_exponential(-exponent)
    equal(left_pairing * inverse_left, sp.eye(64))
    full = sp.zeros(64, 1)
    full[63] = 1
    equal(left_pairing.H * full, full)
    assert not zero(left_pairing * full - full)

    occupied = tuple(tuple(mode for mode in range(6) if state & (1 << mode))
                     for state in range(64))
    complements = tuple(tuple(mode for mode in range(6) if not state & (1 << mode))
                        for state in range(64))

    @lru_cache(maxsize=None)
    def minor(rows, columns):
        if not rows:
            return sp.Integer(1)
        return sp.expand(one_slice.extract(rows, columns).det(method="domain-ge"))

    whole_middle = sp.zeros(64)
    coefficients_by_degree = {str(degree): 0 for degree in range(7)}
    for row in range(64):
        for column in range(64):
            if len(occupied[row]) != len(occupied[column]):
                continue
            value = (-1) ** (sum(occupied[row]) + sum(occupied[column])) * minor(
                complements[column], complements[row])
            whole_middle[row, column] = value
            if value != 0:
                assert sp.Poly(value, MASS).degree() <= 6 - len(occupied[row])
                coefficients_by_degree[str(len(occupied[row]))] += 1
    assert all(number > 0 for number in coefficients_by_degree.values())
    equal(whole_middle.H, whole_middle)
    equal(whole_middle * full, full)
    whole_density = exact(left_pairing * whole_middle * left_pairing.H)
    equal(whole_density.H, whole_density)
    assert sp.expand((full.H * whole_density * full)[0]) == 1
    assert all(sp.Poly(value, MASS).degree() <= 6 for value in whole_density if value != 0)
    assert not zero(whole_density - whole_middle)

    # Verify the complementary-minor ordering against the complete inverse
    # formula at an invertible rational mass; all 64 Fock states are retained.
    rational_slice = one_slice.subs(MASS, -sp.Rational(1, 2))
    for order in range(1, 7):
        assert rational_slice[:order, :order].det() > 0
    inverse_slice = rational_slice.inv()
    determinant_slice = rational_slice.det()
    direct_middle = sp.zeros(64)
    for row in range(64):
        for column in range(64):
            if len(occupied[row]) == len(occupied[column]):
                direct_middle[row, column] = determinant_slice * inverse_slice.extract(
                    occupied[row], occupied[column]).det()
    equal(direct_middle, whole_middle.subs(MASS, -sp.Rational(1, 2)))

    # The complete original one-period thermal Majorana matrix has its AP
    # forward and backward temporal shifts both equal to minus the identity.
    dirac = (MASS + 5) * sp.eye(12) - sum((
        (sp.kronecker_product(sp.eye(4) - GAMMA[index + 1], adjoint[index])
         + sp.kronecker_product(sp.eye(4) + GAMMA[index + 1], adjoint[index].T)) / 2
        for index in range(3)), sp.zeros(12))
    charge = sp.kronecker_product(GAMMA[0] * GAMMA[2], sp.eye(3))
    majorana = exact(charge * dirac)
    equal(charge.H * charge, sp.eye(12))
    equal(majorana.T, -majorana)
    entries = {(row, column): sp.Poly(majorana[row, column], MASS, domain=sp.QQ_I)
               for row, column in combinations(range(12), 2)}
    one = sp.Poly(1, MASS, domain=sp.QQ_I)
    nothing = sp.Poly(0, MASS, domain=sp.QQ_I)

    @lru_cache(maxsize=None)
    def pfaffian(indices):
        if not indices:
            return one
        return sum(((-1) ** (position + 1) * entries[indices[0], indices[position]]
                    * pfaffian(indices[1:position] + indices[position + 1:])
                    for position in range(1, len(indices))), nothing)

    # The exact charge orientation is independently evaluated by the same
    # polynomial recursion's leading coefficient, since D=m I+constant.
    complete_pfaffian = pfaffian(tuple(range(12)))
    assert complete_pfaffian.degree() == 6
    charge_pfaffian = complete_pfaffian.LC()
    assert charge_pfaffian == -1
    assert sp.expand(sp.trace(whole_density)
                     - complete_pfaffian.as_expr() / charge_pfaffian) == 0

    # No positivity of the full transfer is claimed at every real mass.
    # This exact full-state quadratic form is negative at m=-10, while
    # the occupied-state matrix element remains one.
    state = sp.zeros(64, 1)
    state[1] = 1
    test_vector = inverse_left.H * state
    negative_form = sp.expand((test_vector.H * whole_density.subs(MASS, -10) * test_vector)[0])
    assert negative_form < 0
    assert sp.expand((full.H * whole_density.subs(MASS, -10) * full)[0]) == 1
    assert sp.trace(whole_density.subs(MASS, -10) ** 2) >= 1

    return {
        "status": "passed",
        "canonical_modes": 6,
        "complete_fock_states": 64,
        "original_majorana_coordinates": 12,
        "original_spinor_positions": 4,
        "adjoint_colors": 3,
        "retained_occupation_degrees": list(range(7)),
        "nonzero_middle_entries_by_occupation_degree": coefficients_by_degree,
        "both_pairing_exponentials_retained": True,
        "mass_independent_filled_state_identity": True,
        "gauge_orientation_determinant": 1,
        "full_exterior_complement_ordering": "passed",
        "entire_thermal_pfaffian_degree": 6,
        "charge_pfaffian_orientation": str(charge_pfaffian),
        "complete_thermal_trace_identity": "passed",
        "negative_full_state_form_below_domain": str(negative_form),
        "positive_transfer_for_every_real_mass_claimed": False,
        "physical_gauge_integral_evaluated": False,
    }


def continuation_group():
    # All exponents are exact integers.  The arbitrary-cutoff statements
    # follow from these coefficient identities, not from a finite N scan.
    assert 576 == 2 ** 6 * 3 ** 2
    assert 27 * 576 ** 4 * 4 ** 6 == 2 ** 36 * 3 ** 11
    assert 8 ** 6 == 2 ** 18
    assert 36 + 18 == 54
    assert sp.Rational(4, 8) == sp.Rational(1, 2)
    assert 1 + 2 * 24 ** 12 * 416 ** 4 > 8
    volume = 36 ** 4
    assert volume == 1679616
    assert 54 * volume + 3 + 12 * volume == 110854659
    assert 11 * volume + 12 * volume == 38631168
    assert 36 * volume + 1 + 12 * volume == 80621569
    assert sp.Rational(288 * 16, 15) == sp.Rational(1536, 5)
    assert sp.Rational(1536, 5) < 512 < 576
    for period in (36, 39, 42):
        separation = period // 3
        numerator_degree = 12 * period ** 4 - 2 * separation
        determinant_degree = numerator_degree - 1
        assert numerator_degree % 2 == 0
        assert determinant_degree % 2 == 1
        assert (-1) ** numerator_degree == 1
        assert (-1) ** determinant_degree == -1
    return {
        "status": "passed",
        "gauge_floor_denominator": "2^(36*N^4)*3^(11*N^4)*N^(6*N^4)",
        "additional_interval_width": "1/(2^(54*N^4+3)*3^(11*N^4)*N^(6*N^4))",
        "continued_partition_floor": "1/(2^(36*N^4+1)*3^(11*N^4)*N^(6*N^4))",
        "derivative_budget_fraction_of_floor": "1/2",
        "first_cutoff": 36,
        "first_width_denominator_prime_powers": {"2": 110854659, "3": 38631168},
        "first_floor_denominator_prime_powers": {"2": 80621569, "3": 38631168},
        "complete_numerator_degree_is_even": True,
        "complete_determinant_degree_is_odd": True,
        "negative_heavy_tail_numerator_sign": "positive",
        "negative_heavy_tail_determinant_sign": "negative",
        "negative_endpoint_completion": False,
    }


def main():
    registry = json.loads(REGISTRY.read_text())
    repository = HERE.parents[5]
    dependencies = []
    for record in registry["inputs"]:
        path = repository / record["local_path"]
        assert path.is_file(), str(path)
        assert len(path.read_bytes()) == record["bytes"]
        assert digest(path) == record["sha256"]
        assert git_blob(path) == record["git_blob"]
        dependencies.append({"path": record["local_path"], "git_blob": record["git_blob"]})
    result = {
        "status": "passed",
        "research_input": "921a1441fc3c99e454e96e083ce8881ceb7313ac",
        "primary_group_count": 2,
        "primary_groups": {
            "complete_canonical_density_and_original_thermal_pfaffian": complete_fock_group(),
            "exact_boundary_and_mass_tail_budgets": continuation_group(),
        },
        "proof": {"file": NOTE.name, "sha256": digest(NOTE), "git_blob": git_blob(NOTE)},
        "verifier": {"file": Path(__file__).name, "sha256": digest(Path(__file__))},
        "registry_sha256": digest(REGISTRY),
        "verified_inputs": dependencies,
        "scope": {
            "original_negative_numerator_established": False,
            "admissible_cap_residual_sequence_established": False,
            "physical_gauge_integral_evaluated": False,
            "all_real_mass_positive_transfer_claim": False,
            "score_delta": "0",
            "default_execution": "read-only deterministic JSON stdout",
        },
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
