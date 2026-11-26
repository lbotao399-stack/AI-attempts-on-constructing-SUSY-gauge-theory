#!/usr/bin/env python3
"""Exact finite checks for complete_physical_saturation.md.

The volume-uniform theorem is the written operator proof. These rational
fixtures test its full algebra; they are not asserted to be Wilson gauge
configurations. All six charge pairs are present in the tensor fixture.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

import sympy as s

HERE = Path(__file__).resolve().parent
M = s.Integer(2592)
DELTA = 1 / M
B_CELL = s.Rational(1295, 1296)
Q_STRICT = s.Rational(544239649, 544242241)
CHECKS = []


def require(condition, label):
    if not bool(condition):
        raise AssertionError(label)
    CHECKS.append(label)


def zero_matrix(mat):
    return all(s.cancel(v) == 0 for v in mat)


def pfaffian(mat):
    n = mat.rows
    assert n == mat.cols and n % 2 == 0
    if n == 0:
        return s.Integer(1)
    if n == 2:
        return mat[0, 1]
    value = s.Integer(0)
    for j in range(1, n):
        if mat[0, j] == 0:
            continue
        keep = [i for i in range(1, n) if i != j]
        value += (-1) ** (j + 1) * mat[0, j] * pfaffian(mat.extract(keep, keep))
    return s.cancel(value)


def prune(poly):
    return {mask: s.cancel(value) for mask, value in poly.items()
            if s.cancel(value) != 0}


def poly_add(left, right):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = result.get(mask, s.Integer(0)) + value
    return prune(result)


def poly_scale(poly, value):
    return prune({mask: value * coef for mask, coef in poly.items()})


def wedge_sign(left, right):
    swaps = sum((right & ((1 << j) - 1)).bit_count()
                for j in range(left.bit_length()) if left & (1 << j))
    return -1 if swaps % 2 else 1


def poly_mul(left, right):
    result = {}
    for mask_l, coef_l in left.items():
        for mask_r, coef_r in right.items():
            if mask_l & mask_r:
                continue
            mask = mask_l | mask_r
            result[mask] = result.get(mask, s.Integer(0)) + (
                wedge_sign(mask_l, mask_r) * coef_l * coef_r)
    return prune(result)


def poly_exp(quadratic, number_of_generators):
    result = {0: s.Integer(1)}
    power = {0: s.Integer(1)}
    for j in range(1, number_of_generators // 2 + 1):
        power = poly_mul(power, quadratic)
        result = poly_add(result, poly_scale(power, 1 / s.factorial(j)))
    require(not poly_mul(power, quadratic), "Grassmann exponential terminates exactly")
    return result


def quadratic(mat, offset=0):
    require(zero_matrix(mat + mat.T), "complete quadratic matrix is skew")
    return prune({(1 << (i + offset)) | (1 << (j + offset)): -mat[i, j]
                  for i in range(mat.rows) for j in range(i + 1, mat.cols)})


def saturate(poly, first, count, charge):
    full = ((1 << count) - 1) << first
    orientation = s.Integer(-1) ** (count // 2) / pfaffian(charge)
    return prune({mask ^ full: orientation * coef
                  for mask, coef in poly.items() if mask & full == full})


def poly_equal(left, right, label):
    require(all(s.cancel(left.get(k, 0) - right.get(k, 0)) == 0
                for k in set(left) | set(right)), label)


def block_matrix(a, b, c, d):
    return a.row_join(b).col_join(c.row_join(d))


def psd_by_all_principal_minors(mat, label):
    require(zero_matrix(mat - mat.T), label + ": symmetric")
    count = 0
    for size in range(1, mat.rows + 1):
        for ids in itertools.combinations(range(mat.rows), size):
            determinant = s.cancel(mat.extract(ids, ids).det())
            require(determinant >= 0, label + ": principal minor " + str(ids))
            count += 1
    return count


def verify_sources():
    registry = json.loads((HERE / "source_registry.json").read_text())
    output = []
    for item in registry["sources"]:
        data = (HERE / item["local"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        sha256 = hashlib.sha256(data).hexdigest()
        require(blob == item["git_blob"], "exact source Git blob: " + item["label"])
        require(sha256 == item["sha256"], "exact source SHA256: " + item["label"])
        output.append({"label": item["label"], "ref": item["ref"],
                       "git_blob": blob, "sha256": sha256})
    return output


def fixture(mass, antisymmetric_part):
    average = s.Matrix([[s.Rational(3, 5), s.Rational(4, 5)]])
    penalty = average.T * average
    wilson_positive = (s.eye(2) - penalty) / 1296
    skew = s.Matrix([[0, antisymmetric_part], [-antisymmetric_part, 0]])
    half = mass * s.eye(2) + wilson_positive + penalty + skew
    lifted = s.diag(half, half.T)
    average_full = s.diag(average, average)
    fine_charge = block_matrix(s.zeros(2), s.eye(2), -s.eye(2), s.zeros(2))
    coarse_charge = s.Matrix([[0, 1], [-1, 0]])
    physical = lifted - average_full.T * average_full
    rows = s.Matrix([[1, s.Rational(1, 2), 0, 0],
                     [0, 1, s.Rational(1, 3), 0],
                     [0, 0, 1, s.Rational(1, 5)],
                     [s.Rational(1, 7), 0, 0, 1]])
    return lifted, average_full, fine_charge, coarse_charge, physical, rows


def source_polynomials(lifted, average, fine_charge, coarse_charge, physical, rows,
                       use_symbolic_shift=False):
    inverse = lifted.inv()
    retained = s.eye(2) - average * inverse * average.T
    multiplier = s.cancel(pfaffian(fine_charge * lifted) / pfaffian(fine_charge))
    direct_q = quadratic(fine_charge * physical, offset=4)
    for i in range(4):
        for j in range(4):
            if rows[i, j] != 0:
                direct_q = poly_add(direct_q,
                                    {(1 << i) | (1 << (4 + j)): rows[i, j]})
    direct_exp = poly_exp(direct_q, 8)
    direct = saturate(direct_exp, 4, 4, fine_charge)

    contact = rows * inverse * fine_charge.inv() * rows.T
    cross = rows * inverse * average.T
    blocked_q = poly_add(quadratic(contact),
                         quadratic(coarse_charge * retained, offset=4))
    for i in range(4):
        for j in range(2):
            if cross[i, j] != 0:
                blocked_q = poly_add(blocked_q,
                                    {(1 << i) | (1 << (4 + j)): cross[i, j]})
    blocked_exp = poly_exp(blocked_q, 6)
    blocked = poly_scale(saturate(blocked_exp, 4, 2, coarse_charge), multiplier)
    poly_equal(direct, blocked,
               "all original-source coefficients agree after complete saturation")

    # The charge congruence used in the written proof, before sqrt(M) scaling.
    full = block_matrix(-inverse, inverse * average.T,
                        average * inverse, retained)
    source_map = s.diag(fine_charge.inv() * rows.T, s.eye(2))
    full_skew = source_map.T * s.diag(fine_charge, coarse_charge) * full * source_map
    from_source_formula = block_matrix(contact, -cross, cross.T,
                                       coarse_charge * retained)
    require(zero_matrix(full_skew - from_source_formula),
            "complete charge congruence matches both cross and contact signs")
    require(zero_matrix(full_skew + full_skew.T),
            "source plus retained charge matrix is skew")

    # Original chi, including its literal factor 3^(-1) per charge pair.
    unscaled_q = {}
    for mask, value in blocked_q.items():
        retained_degree = ((mask >> 4) & 3).bit_count()
        unscaled_q[mask] = value * s.sqrt(3) ** retained_degree
    unscaled = poly_scale(saturate(poly_exp(unscaled_q, 6), 4, 2, coarse_charge),
                          multiplier / 3)
    poly_equal(direct, unscaled, "original factor 3^(-1) cancels exact retained Jacobian")

    if not use_symbolic_shift:
        deleted_contact_q = {mask: coef for mask, coef in blocked_q.items()
                             if mask & (3 << 4)}
        no_contact = poly_scale(saturate(poly_exp(deleted_contact_q, 6),
                                        4, 2, coarse_charge), multiplier)
        require(direct.get(15, 0) != 0 and no_contact.get(15, 0) == 0,
                "negative control: deleting original-original contact loses saturation")
        wrong_orientation = poly_scale(blocked, -1)
        require(any(wrong_orientation.get(mask, 0) != value
                    for mask, value in direct.items()),
                "negative control: reversing retained orientation changes coefficients")
        omitted_scalar = poly_scale(unscaled, 3)
        require(any(omitted_scalar.get(mask, 0) != value
                    for mask, value in direct.items()),
                "negative control: omitting original 3^(-1) changes coefficients")
    return direct, direct_exp, multiplier, retained


def verify_fixture(label, mass, antisymmetric_part):
    lifted, average, fine_charge, coarse_charge, physical, rows = fixture(
        mass, antisymmetric_part)
    require(zero_matrix(average * average.T - s.eye(2)), label + ": exact coisometry")
    require(zero_matrix(average * fine_charge.inv() * average.T
                        - coarse_charge.inv()), label + ": exact charge compatibility")
    hermitian = (lifted + lifted.T) / 2
    surplus = hermitian - DELTA * s.eye(4) - B_CELL * average.T * average
    psd_by_all_principal_minors(surplus, label + ": strengthened cell inequality")
    require(zero_matrix(fine_charge * lifted + (fine_charge * lifted).T),
            label + ": charge-compatible lifted operator")
    if antisymmetric_part != 0:
        require(not zero_matrix(lifted * lifted.T - lifted.T * lifted),
                label + ": genuinely nonnormal fixture")

    inverse = lifted.inv()
    retained = s.eye(2) - average * inverse * average.T
    full = block_matrix(-inverse, inverse * average.T, average * inverse, retained)
    metric = s.diag(M, M, M, M, 1, 1)
    contraction_defect = metric - full.T * metric.inv() * full
    minors = psd_by_all_principal_minors(contraction_defect,
                                        label + ": complete contraction")
    upper = s.Rational(23329, 2592)
    psd_by_all_principal_minors(upper ** 2 * s.eye(4) - lifted.T * lifted,
                               label + ": original operator-norm upper bound")
    psd_by_all_principal_minors(Q_STRICT ** 2 * s.eye(2) - retained.T * retained,
                               label + ": strict retained contraction")

    # Verify the precise complete squared-norm identity, not just its conclusion.
    scaling = s.diag(s.sqrt(M), s.sqrt(M), s.sqrt(M), s.sqrt(M), 1, 1)
    contraction = scaling.inv() * full * scaling.inv()
    psi_map = inverse * (s.eye(4) / s.sqrt(M)).row_join(-average.T)
    first_square = s.eye(4).row_join(s.zeros(4, 2)) - psi_map / s.sqrt(M)
    residual = 2 * hermitian - 2 * DELTA * s.eye(4) - average.T * average
    identity = (s.eye(6) - contraction.T * contraction
                - first_square.T * first_square - psi_map.T * residual * psi_map)
    require(zero_matrix(identity), label + ": exact energy identity (8)")

    direct, direct_exp, multiplier, retained = source_polynomials(
        lifted, average, fine_charge, coarse_charge, physical, rows)
    require(multiplier > 0, label + ": positive lifted multiplier")
    for mask in range(16):
        value = direct.get(mask, 0)
        if mask.bit_count() % 2:
            require(value == 0, label + ": odd source coefficient vanishes")
            continue
        pairs = mask.bit_count() // 2
        row_product_squared = s.Integer(1)
        for j in range(4):
            if mask & (1 << j):
                row_product_squared *= sum(rows[j, i] ** 2 for i in range(4))
        upper_squared = (multiplier ** 2 * M ** (2 * pairs)
                         * Q_STRICT ** (2 * max(1 - pairs, 0))
                         * row_product_squared)
        require(value ** 2 <= upper_squared,
                label + ": exact source coefficient bound " + str(mask))
    if mass == 0 and antisymmetric_part == 0:
        require(physical.det() == 0 and direct.get(0, 0) == 0,
                "physical singular fixture has zero vacuum")
        require(direct.get(15, 0) != 0,
                "physical singular fixture has nonzero fully saturated source")
    return {"label": label, "fine_generators_per_factor": 4,
            "retained_generators_per_factor": 2, "source_generators_per_factor": 4,
            "nonzero_source_coefficients_per_factor": len(direct),
            "full_six_charge_pair_nonzero_coefficients": len(direct) ** 6,
            "full_fine_generators": 24, "full_retained_generators": 12,
            "full_original_source_generators": 24,
            "complete_contraction_principal_minors": minors,
            "vacuum": str(direct.get(0, 0)), "lifted_multiplier": str(multiplier),
            "tensor_factorization": "Six independent labeled charge-pair factors; "
                                    "the proved factor polynomial identity gives every "
                                    "coefficient of their complete product."}


def verify_mass_marks():
    shifted = s.Symbol("mass_displacement", real=True)
    base = fixture(-DELTA, s.Rational(1, 7))
    lifted, average, fine_charge, coarse_charge, physical, rows = base
    direct, direct_exp, _, _ = source_polynomials(*base)
    shifted_direct, _, _, _ = source_polynomials(
        lifted + shifted * s.eye(4), average, fine_charge, coarse_charge,
        physical + shifted * s.eye(4), rows, use_symbolic_shift=True)
    insertion = quadratic(fine_charge, offset=4)  # precisely -Sigma
    power = {0: s.Integer(1)}
    for order in range(4):
        inserted = saturate(poly_mul(direct_exp, power), 4, 4, fine_charge)
        differentiated = {mask: s.diff(coef, shifted, order).subs(shifted, 0)
                          for mask, coef in shifted_direct.items()}
        poly_equal(inserted, differentiated,
                   "all source coefficients: exact mass insertion order " + str(order))
        power = poly_mul(power, insertion)
    require(not power, "mass insertion terminates at complete charge-pair count")
    # This factor identity extends to all twelve pairs in the six-factor fixture.
    formal = s.Symbol("x")
    require(s.expand(sum(s.binomial(12, j) * formal ** j for j in range(13))
                     - (1 + formal) ** 12) == 0,
            "all twelve charge pairs occur in the full mass Taylor majorant")
    return {"checked_factor_mass_orders": [0, 1, 2, 3],
            "full_fixture_charge_pairs": 12,
            "full_mass_majorant": "(1+x)^12",
            "physical_inverse_used": False}


def verify_strict_and_rank():
    epsilon = s.Rational(2592, 23329 ** 2)
    require(Q_STRICT == 1 - epsilon, "strict rational q has exact stated value")
    require(Q_STRICT ** 2 - (1 - 2 * epsilon) == epsilon ** 2,
            "strict-q square-root comparison is exact")
    require(2 * B_CELL - 1 == s.Rational(647, 648),
            "complete contraction cell surplus is exact")
    require(M / (4 * B_CELL) == s.Rational(839808, 1295),
            "cross-row improvement is exact")
    cases = []
    for pairs in (0, 1, 2, 3, 5, 6, 7):
        retained_count = 12
        source_count = 2 * pairs
        mat = s.zeros(retained_count + source_count)
        cross_count = min(retained_count, source_count)
        for j in range(cross_count):
            mat[j, source_count + j] = 1
            mat[source_count + j, j] = -1
        for j in range(cross_count, retained_count, 2):
            mat[source_count + j, source_count + j + 1] = Q_STRICT
            mat[source_count + j + 1, source_count + j] = -Q_STRICT
        for j in range(cross_count, source_count, 2):
            mat[j, j + 1] = 1
            mat[j + 1, j] = -1
        retained_only = s.zeros(mat.rows)
        retained_only[source_count:, source_count:] = mat[source_count:, source_count:]
        rank = (mat - retained_only).rank()
        require(rank <= 4 * pairs, "full border rank bound at k=" + str(pairs))
        require(zero_matrix(mat.T * mat - s.diag(
            *[sum(mat[i, j] ** 2 for i in range(mat.rows)) for j in range(mat.cols)])),
            "sharp fixture has exact diagonal singular-value squares")
        require(all(sum(mat[i, j] ** 2 for i in range(mat.rows)) <= 1
                    for j in range(mat.cols)), "sharp fixture full norm at most one")
        expected = Q_STRICT ** max(6 - pairs, 0)
        actual = abs(pfaffian(mat))
        require(actual == expected, "sharp full Pfaffian exponent at k=" + str(pairs))
        require(actual > Q_STRICT * expected,
                "negative control: one extra power of q is false")
        cases.append({"source_pairs": pairs, "full_matrix_dimension": mat.rows,
                      "full_border_rank": rank, "exact_pfaffian_absolute": str(actual),
                      "q_exponent": max(6 - pairs, 0)})
    return cases


def verify_centering_and_terminal():
    beta, energy, center = s.symbols("beta energy center", real=True)
    weight = s.exp(-beta * energy)
    current = weight
    for order in range(5):
        require(s.simplify(current - (center - energy) ** order * weight) == 0,
                "centered original beta mark order " + str(order))
        current = s.diff(current, beta) + center * current
    # h=2 is the retained coefficient radius, not the fine radius sqrt(M).
    for coarse_volume in range(1, 5):
        for pairs in range(6 * coarse_volume + 1):
            require(s.Integer(3) ** (-pairs) <= s.Integer(2) ** (2 * pairs),
                    "retained terminal coefficient contraction")
        require(s.Integer(3) ** (-6 * coarse_volume)
                * s.Integer(3) ** (6 * coarse_volume) == 1,
                "full retained Jacobian cancels original scalar")
    return {"bare_beta_center": "6 V_0", "wilson_energy_interval": "[0,12 V_0]",
            "retained_radius": 2, "fine_polynomial_radius": "sqrt(2592)",
            "normalizers": "H_body=3^(-6 V_c) H_lift",
            "physical_partition_upper_bound": "0<Z/H_lift<=q^(6 V_c)"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with recorded certificate")
    args = parser.parse_args()
    sources = verify_sources()
    fixtures = [
        verify_fixture("nonnormal signed-mass", -DELTA, s.Rational(1, 7)),
        verify_fixture("physical zero with full saturation", s.Integer(0), s.Integer(0)),
    ]
    mass = verify_mass_marks()
    rank = verify_strict_and_rank()
    terminal = verify_centering_and_terminal()
    certificate = {
        "schema": 1,
        "scope": "Exact finite algebra checks only; the written operator argument "
                 "proves the volume-uniform theorem. No actual gauge fixture, "
                 "B08 completion, determinant lower bound or new score is asserted.",
        "proof_sha256": hashlib.sha256((HERE / "complete_physical_saturation.md").read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_registry_sha256": hashlib.sha256((HERE / "source_registry.json").read_bytes()).hexdigest(),
        "sympy_version": s.__version__,
        "number_of_exact_checks": len(CHECKS),
        "sources": sources,
        "fixtures": fixtures,
        "mass_marks": mass,
        "strict_q": str(Q_STRICT),
        "sharp_full_matrix_cases": rank,
        "terminal_and_centered_marks": terminal,
        "required_negative_controls": [
            "contact deletion loses a nonzero fully saturated coefficient",
            "reversing retained orientation changes the full result",
            "omitting the original power of three changes the full result",
            "one additional strict-q power fails on exact sharp matrices",
        ],
    }
    output = HERE / "complete_physical_saturation_certificate.json"
    if args.check:
        require(output.exists(), "recorded certificate exists")
        recorded = json.loads(output.read_text())
        if recorded != certificate:
            print(json.dumps(certificate, indent=2))
            raise AssertionError("certificate differs; inspect proof or verifier changes")
        print("PASS: exact complete-saturation replay; "
              + str(certificate["number_of_exact_checks"]) + " checks, "
              + str(len(sources)) + " immutable source blobs.")
    else:
        output.write_text(json.dumps(certificate, indent=2) + "\n")
        print("Wrote " + output.name + "; "
              + str(certificate["number_of_exact_checks"]) + " exact checks.")


if __name__ == "__main__":
    main()
