#!/usr/bin/env python3
"""Exact finite controls for native_body_face.md.

Author: ChatGPT GPT-6 Astra Pro, terminal_normalization agent.
Human operator: Li Botao. No physical gauge integral or Lean build is run.
The default and --check modes never mutate artifacts. --write regenerates
the certificate and the full twelve-source coefficient table.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from math import factorial
from pathlib import Path
import platform

import sympy as sp

HERE = Path(__file__).resolve().parent
PROOF = HERE / "native_body_face.md"
REGISTRY = HERE / "source_registry.json"
CERTIFICATE = HERE / "native_body_face_certificate.json"
TABLE = HERE / "majorana_source_coefficients.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def rational(x):
    x = sp.cancel(x)
    assert x.is_Rational, x
    return Fraction(int(sp.numer(x)), int(sp.denom(x)))


def tau(matrix):
    value = sp.simplify(sp.trace(matrix) / 2)
    assert sp.simplify(sp.im(value)) == 0
    return sp.simplify(sp.re(value))


def pfaffian(matrix):
    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return sp.Integer(1)
        result = sp.Integer(0)
        for j in range(1, len(indices)):
            coefficient = matrix[indices[0], indices[j]]
            if coefficient:
                rest = indices[1:j] + indices[j + 1:]
                result += (-1) ** (j + 1) * coefficient * recurse(rest)
        return sp.cancel(result)
    return recurse(tuple(range(matrix.rows)))


def wedge_sign(left, right):
    inversions = 0
    while left:
        bit = left & -left
        inversions += (right & (bit - 1)).bit_count()
        left -= bit
    return -1 if inversions % 2 else 1


def multiply(left, right):
    answer = {}
    for lm, lv in left.items():
        for rm, rv in right.items():
            if lm & rm:
                continue
            mask = lm | rm
            answer[mask] = answer.get(mask, Fraction(0)) + wedge_sign(lm, rm) * lv * rv
    return {m: v for m, v in answer.items() if v}


def exponential_quadratic(matrix):
    assert matrix == -matrix.T
    quadratic = {}
    for i, j in combinations(range(matrix.rows), 2):
        if matrix[i, j]:
            quadratic[(1 << i) | (1 << j)] = rational(matrix[i, j])
    answer = {0: Fraction(1)}
    power = {0: Fraction(1)}
    for degree in range(1, matrix.rows // 2 + 1):
        power = multiply(power, quadratic)
        for mask, coefficient in power.items():
            answer[mask] = answer.get(mask, Fraction(0)) + coefficient / factorial(degree)
    assert not multiply(power, quadratic)
    return {m: v for m, v in answer.items() if v}


def substitute(poly, matrix):
    rows = [{1 << j: rational(matrix[i, j]) for j in range(matrix.cols)
             if matrix[i, j]} for i in range(matrix.rows)]

    @lru_cache(None)
    def monomial(mask):
        if not mask:
            return {0: Fraction(1)}
        bit = mask & -mask
        index = bit.bit_length() - 1
        return multiply(rows[index], monomial(mask ^ bit))

    answer = {}
    for mask, coefficient in poly.items():
        for outmask, value in monomial(mask).items():
            answer[outmask] = answer.get(outmask, Fraction(0)) + coefficient * value
    return {m: v for m, v in answer.items() if v}


def matrix_controls():
    I = sp.eye(2)
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1),
    )
    axes = tuple(sp.I * p for p in pauli)
    g = (3 * I + 4 * axes[2]) / 5
    u = (7 * I + 24 * axes[0]) / 25
    v = (5 * I + 12 * axes[1]) / 13
    h0 = (15 * I + 8 * axes[2]) / 17
    for value in (g, u, v, h0):
        assert sp.simplify(value.H * value) == I
        assert sp.simplify(value.det()) == 1

    def conjugate(value):
        return sp.simplify(g * value * g.H)

    # Noncommuting word; actual inverse order is retained.
    word = u * v.H * h0 * u.H * v
    assert conjugate(word) == sp.simplify(conjugate(u) * conjugate(v).H * conjugate(h0) * conjugate(u).H * conjugate(v))
    assert tau(conjugate(word)) == tau(word)

    # The selected-frame proof is analytic. Here the fallback expression,
    # connector, candidate cost and score price are checked algebraically.
    fallback = u.H * v
    assert conjugate(fallback) == sp.simplify(conjugate(u).H * conjugate(v))
    connector = u * v * h0.H
    assert conjugate(connector) == sp.simplify(conjugate(u) * conjugate(v) * conjugate(h0).H)
    assert tau(conjugate(connector) * conjugate(h0).H) == tau(connector * h0.H)

    for axis in axes:
        flip = next(a for a in axes if a * axis == -axis * a)
        assert flip.H * axis * flip == -axis

    # The four Pauli conjugations kill the full traceless matrix exactly.
    orbit = [c * v * c.H for c in (I,) + axes]
    assert sp.simplify(sum(orbit, sp.zeros(2)) / 4) == tau(v) * I
    for axis in axes:
        assert sum(tau(axis * q.H) for q in orbit) == 0

    # SU(2) chord/price normalization, with a noncentral rational field.
    chord_square = (u - I).H * (u - I)
    assert chord_square == sp.Rational(36, 25) * I
    assert 1 - tau(u) == sp.Rational(18, 25)
    assert u - tau(u) * I == sp.Rational(24, 25) * axes[0]

    # Positive conjugation-invariant weights may have either contrast sign.
    # Their exact log ratios for one bond are k*trace((V-I)Q^{-1}).
    assert tau((u - I) * I) == -sp.Rational(18, 25)
    assert tau((u - I) * (-I)) == sp.Rational(18, 25)
    # Without symmetry Q=-A gives C/k=24/25 > price(V)=18/25.
    asymmetric_Q = -axes[0]
    contrast_over_k = -tau((u - I) * asymmetric_Q.H)
    assert contrast_over_k == sp.Rational(24, 25) > 1 - tau(u)

    # A complete invariant mass mark: two conjugacy orbits, independent
    # positive symbolic noise normalizers and a genuinely mass-dependent body.
    mass = sp.symbols("mass", real=True)
    z1, z2 = sp.symbols("z1 z2", positive=True)
    p1, p2 = (2 + mass) ** 2, (3 - mass) ** 2
    orbit2 = [c * u * c.H for c in (I,) + axes]
    normalization = 4 * (z1 * p1 + z2 * p2)
    for axis in axes:
        raw = sum(z1 * p1 * tau(axis * q.H) for q in orbit)
        raw += sum(z2 * p2 * tau(axis * q.H) for q in orbit2)
        marked = sum(z1 * sp.diff(p1, mass) * tau(axis * q.H) for q in orbit)
        marked += sum(z2 * sp.diff(p2, mass) * tau(axis * q.H) for q in orbit2)
        assert sp.expand(raw) == 0
        assert sp.expand(marked) == 0
        # Differentiate the complete quotient, including its denominator.
        assert sp.simplify(sp.diff(raw / normalization, mass)) == 0

    return axes, g, {
        "group_matrix_dimension": 2,
        "noncommuting_word_length": 5,
        "full_traceless_axes_checked": 3,
        "finite_conjugation_orbit_size": 4,
        "mass_mark_orbits": 2,
        "rational_chord_square": "36/25",
        "rational_price": "18/25",
        "sharp_positive_contrast_over_k": "18/25",
        "negative_contrast_over_k": "-18/25",
        "broken_symmetry_contrast_over_k": "24/25",
        "broken_symmetry_quadratic_bound_rejected": True,
    }


def source_controls(axes, g):
    adjoint = sp.Matrix([
        [-tau(axes[i] * g * axes[j] * g.H) for j in range(3)]
        for i in range(3)
    ])
    assert adjoint.T * adjoint == sp.eye(3)
    assert adjoint.det() == 1
    rotation = sp.kronecker_product(sp.eye(4), adjoint)
    charge4 = sp.diag(sp.Matrix([[0, 1], [-1, 0]]),
                      sp.Matrix([[0, 1], [-1, 0]]))
    charge = sp.kronecker_product(charge4, sp.eye(3))
    lifted = sp.kronecker_product(sp.eye(4), sp.diag(2, 3, 5))
    rotated_lifted = rotation * lifted * rotation.T
    inverse = lifted.inv()
    rotated_inverse = rotated_lifted.inv()
    assert rotation.T * charge * rotation == charge
    assert rotation.det() == 1
    assert rotated_inverse == rotation * inverse * rotation.T
    raw_pf = pfaffian(charge * lifted)
    raw_pf_rotated = pfaffian(charge * rotated_lifted)
    charge_pf = pfaffian(charge)
    assert raw_pf == raw_pf_rotated
    assert raw_pf / charge_pf == 900
    assert sp.Rational(1, 3 ** 6) * raw_pf / charge_pf == sp.Rational(100, 81)

    # The full twelve-source contact, with its physical minus sign and
    # the entire charge matrix. No spin/color coordinate is omitted.
    contact = -inverse * charge.inv()
    rotated_contact = -rotated_inverse * charge.inv()
    original = exponential_quadratic(contact)
    rotated = exponential_quadratic(rotated_contact)
    pulled_back = substitute(rotated, rotation)
    assert original == pulled_back
    # Independent Pfaffian-minor identity for every ordered source subset.
    all_indices = range(12)
    for mask in range(1 << 12):
        indices = [i for i in all_indices if mask & (1 << i)]
        expected = (pfaffian(contact.extract(indices, indices))
                    if len(indices) % 2 == 0 else sp.Integer(0))
        assert original.get(mask, Fraction(0)) == rational(expected)
        complement = [i for i in all_indices if not mask & (1 << i)]
        complementary = (sp.Integer((-1) ** (sum(indices) + len(indices) // 2))
                         * pfaffian((charge * lifted).extract(complement, complement))
                         / raw_pf if len(indices) % 2 == 0 else sp.Integer(0))
        assert original.get(mask, Fraction(0)) == rational(complementary)
    # Deleting the contact changes the full source polynomial.
    assert original != {0: Fraction(1)}
    assert original[9] == Fraction(1, 2)  # eta_0 eta_3, fixed ordering.

    # Full retained quadratic and mixed/contact matrices transform together.
    # Q=I/2 is only a finite algebra fixture, not the physical centered kernel.
    Q = sp.eye(12) / 2
    Qrot = rotation * Q * rotation.T
    schur = 3 * sp.eye(12) - 3 * Q * inverse * Q.T
    schur_rot = 3 * sp.eye(12) - 3 * Qrot * rotated_inverse * Qrot.T
    mean = inverse * Q.T
    mean_rot = rotated_inverse * Qrot.T
    assert schur_rot == rotation * schur * rotation.T
    assert mean_rot == rotation * mean * rotation.T
    assert rotation.T * rotated_contact * rotation == contact
    # These coefficient identities imply equality of every degree in the
    # entire finite exponential; the 24-variable exponential is not enumerated.
    rows = []
    for mask in range(1 << 12):
        rows.append([
            format(mask, "03x"),
            str(original.get(mask, Fraction(0))),
            str(rotated.get(mask, Fraction(0))),
            str(pulled_back.get(mask, Fraction(0))),
        ])
    table = {
        "scope": "Complete finite twelve-source contact fixture; not a physical lattice evaluation.",
        "source_generators": 12,
        "columns": ["hex_subset_mask", "original", "rotated", "rotated_after_full_source_substitution"],
        "rows": rows,
    }
    results = {
        "spinor_coordinates": 4,
        "color_coordinates": 3,
        "all_source_subset_labels": 4096,
        "nonzero_original_coefficients": len(original),
        "nonzero_rotated_coefficients": len(rotated),
        "nonzero_pulled_back_coefficients": len(pulled_back),
        "all_pfaffian_minor_coefficients_checked": 4096,
        "all_action_complementary_minors_and_signs_checked": 4096,
        "charge_pfaffian": str(charge_pf),
        "full_pfaffian": str(raw_pf),
        "charge_normalized_pfaffian": "900",
        "retained_scalar_with_3_power": "100/81",
        "determinant_of_full_color_rotation": "1",
        "contact_deletion_rejected": True,
        "retained_quadratic_and_mixed_covariance_checked": True,
        "full_24_variable_exponential_enumerated": False,
    }
    return table, results


def stripe_controls(period=16):
    def step(site, axis):
        result = list(site)
        result[axis] = (result[axis] + 1) % period
        return tuple(result)

    def link_power(site, axis):
        return int(axis == 0 and site[1] % 2 == 0)

    link_count = 0
    plaquettes = {str(pair): {-1: 0, 0: 0, 1: 0} for pair in combinations(range(4), 2)}
    for site in product(range(period), repeat=4):
        link_count += sum(link_power(site, axis) for axis in range(4))
        for a, b in combinations(range(4), 2):
            power = (link_power(site, a) + link_power(step(site, a), b)
                     - link_power(step(site, b), a) - link_power(site, b))
            assert power in (-1, 0, 1)
            plaquettes[str((a, b))][power] += 1
    assert link_count == period ** 4 // 2
    for pair in combinations(range(4), 2):
        counts = plaquettes[str(pair)]
        if pair == (0, 1):
            assert counts == {-1: period ** 4 // 2, 0: 0, 1: period ** 4 // 2}
        else:
            assert counts == {-1: 0, 0: period ** 4, 1: 0}
    return {
        "coarse_period": period,
        "sites": period ** 4,
        "all_positive_bonds_inspected": 4 * period ** 4,
        "marked_bonds": link_count,
        "all_plaquettes_inspected": 6 * period ** 4,
        "oriented_stripe_plaquette_counts": {
            key: {str(k): v for k, v in value.items()} for key, value in plaquettes.items()
        },
        "sum_price_divided_by_chord_square": str(Fraction(link_count, 2)),
        "leg_lower_factor_over_direct_chord_square": str(Fraction(period ** 4, 4)),
    }


def reset_controls():
    # Exact native geometry cancellation, without setting leg=Wilson action.
    k, h, sites, direct, ell, target, background, add = sp.symbols(
        "k h sites direct ell target background add", positive=True)
    numerator = k * sites * h ** 2 / 4
    leg_floor = direct * sites * h ** 2 / 4
    assert sp.cancel(numerator / leg_floor) == k / direct

    # Constructed monotone residual only: F=(b+d)ell+background+add-C.
    # C=3, b=1, ell=2, background=add=0 -> root d=1/2, B=3/2.
    b = Fraction(1)
    ell_value = Fraction(2)
    contrast = Fraction(3)
    target_value = Fraction(2)
    root = contrast / ell_value - b
    target_correction = target_value - b
    residual_at_target = (b + target_correction) * ell_value - contrast
    assert root == Fraction(1, 2)
    assert residual_at_target == 1 > 0
    assert b + root < target_value
    assert not b + root > target_value
    return {
        "native_leg_ratio_exact": "k / Clip.direct",
        "synthetic_monotone_residual_root": str(root),
        "synthetic_output_coupling": str(b + root),
        "synthetic_target": str(target_value),
        "synthetic_residual_at_target": str(residual_at_target),
        "positive_residual_means_output_below_target": True,
        "reversed_face_conclusion_rejected": True,
    }


def run():
    assert sp.__version__ == "1.14.0"
    proof = PROOF.read_bytes()
    assert b"\r" not in proof
    registry_bytes = REGISTRY.read_bytes()
    registry = json.loads(registry_bytes)
    assert registry["input_main"] == "a4d470c9c68d30df6db51bd42ad8749dffe54de9"
    assert len(registry["sources"]) == 12
    for item in registry["sources"]:
        assert len(item["ref"]) == 40
        assert len(item["git_blob"]) == 40
        assert len(item["sha256"]) == 64
        assert item["bytes"] > 0
    axes, g, group = matrix_controls()
    table, source = source_controls(axes, g)
    table_bytes = (json.dumps(table, ensure_ascii=False, separators=(",", ":")) + "\n").encode()
    certificate = {
        "schema": 1,
        "scope": "Exact finite group, complete twelve-source, stripe geometry and residual controls. Analytic native-measure theorem is in the proof; no physical integral, Branches construction, full trajectory or Lean build is certified.",
        "human_operator": "Li Botao",
        "author_system": "ChatGPT, GPT-6 Astra Pro",
        "author_agent": "terminal_normalization",
        "proof_sha256": digest(proof),
        "proof_git_blob": blob(proof),
        "verifier_sha256": digest(Path(__file__).read_bytes()),
        "source_registry_sha256": digest(registry_bytes),
        "source_table_sha256": digest(table_bytes),
        "source_table_git_blob": blob(table_bytes),
        "runtime": {"python": platform.python_version(), "sympy": sp.__version__},
        "group_and_mark_controls": group,
        "complete_source_controls": source,
        "native_stripe_controls": stripe_controls(),
        "native_reset_controls": reset_controls(),
        "excluded_claims": [
            "No actual compact gauge integration or new regulator.",
            "No proof constructing the original Branches witness.",
            "No pointwise positivity after the retained Majorana field is integrated.",
            "No positive lower contrast or opposite coupling face.",
            "No mass independence of the nonflat contrast or uniform second response.",
            "No source projection, spin/color removal or new mass condition.",
            "No admitted fixed-output trajectory or B08/C16 completion.",
            "No Lean build or formal verification."
        ],
    }
    certificate_bytes = (json.dumps(certificate, ensure_ascii=False, indent=2) + "\n").encode()
    return table_bytes, certificate_bytes, certificate


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Recompute and compare every frozen certificate/table byte.")
    parser.add_argument("--write", action="store_true", help="Regenerate author certificate and complete coefficient table.")
    args = parser.parse_args()
    assert not (args.check and args.write)
    table_bytes, certificate_bytes, certificate = run()
    if args.write:
        TABLE.write_bytes(table_bytes)
        CERTIFICATE.write_bytes(certificate_bytes)
    else:
        assert TABLE.read_bytes() == table_bytes, "complete coefficient table differs"
        assert CERTIFICATE.read_bytes() == certificate_bytes, "certificate differs"
    print("PASS full SU(2) matrix, ordered transport, fallback, conjugation and mass-mark identities")
    print("PASS all 4096 twelve-source coefficients and independent complementary Pfaffian checks")
    print("PASS retained quadratic, mixed source and complete contact covariance")
    print("PASS all 262144 bonds and 393216 plaquettes of the actual period-16 stripe geometry")
    print("PASS exact native residual sign and negative controls")
    print("PASS proof, verifier, source registry and complete coefficient table hashes")
    print("RESULT: bounded analytic first-body supplier; no physical integral, two-sided shooting or Lean build")
    print("certificate_sha256", digest(certificate_bytes))


if __name__ == "__main__":
    main()

