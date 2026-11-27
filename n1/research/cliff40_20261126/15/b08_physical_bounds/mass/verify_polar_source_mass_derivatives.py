#!/usr/bin/env python3
"""Exact six-mode algebra checks; not a Wilson path-integral simulation."""

import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


HERE = Path(__file__).resolve().parent
COUNTS = {}


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    COUNTS[name.split(":", 1)[0]] = COUNTS.get(name.split(":", 1)[0], 0) + 1


def equal(name, left, right):
    if left == right:
        check(name, True)
    elif isinstance(left, sp.MatrixBase) and isinstance(right, sp.MatrixBase):
        check(name, (left - right).applyfunc(sp.simplify) == sp.zeros(*left.shape))
    else:
        check(name, left == right)


def zero_like(matrix):
    return sp.zeros(*matrix.shape)


def const(matrix):
    return [matrix, zero_like(matrix), zero_like(matrix)]


def canonical(jet):
    return [matrix.applyfunc(sp.expand) for matrix in jet]


def mul(left, right):
    return canonical([
        left[0] * right[0],
        left[1] * right[0] + left[0] * right[1],
        left[2] * right[0] + 2 * left[1] * right[1] + left[0] * right[2],
    ])


def kron(left, right):
    return canonical([
        sp.kronecker_product(left[0], right[0]),
        sp.kronecker_product(left[1], right[0]) + sp.kronecker_product(left[0], right[1]),
        sp.kronecker_product(left[2], right[0])
        + 2 * sp.kronecker_product(left[1], right[1])
        + sp.kronecker_product(left[0], right[2]),
    ])


def inverse(jet):
    value = jet[0].inv()
    return canonical([
        value,
        -value * jet[1] * value,
        2 * value * jet[1] * value * jet[1] * value - value * jet[2] * value,
    ])


def adjoint(jet):
    return [x.conjugate().T for x in jet]


def fermions(n):
    matrices = []
    for i in range(n):
        c = sp.zeros(2**n)
        for occupied in range(2**n):
            if occupied & (1 << i):
                sign = (-1) ** ((occupied & ((1 << i) - 1)).bit_count())
                c[occupied ^ (1 << i), occupied] = sign
        matrices.append(c)
    return matrices


def derivative_jet(matrix, parameter):
    return [matrix.diff(parameter, order).subs(parameter, 0).applyfunc(sp.simplify) for order in range(3)]


def make_pair(pair_number, phase, direction):
    parameter = sp.Symbol("s", real=True)
    rotation = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5)],
                          [sp.Rational(4, 5), sp.Rational(3, 5)]])
    bare = rotation * sp.diag(1, 4) * rotation.T
    B = bare + parameter * direction
    determinant = sp.expand(B.det())
    A = sp.Rational(9, 4) * phase * sp.Matrix([[0, 1], [-1, 0]])
    c = fermions(2)
    E = sp.eye(4) - A[0, 1] * c[0] * c[1]
    G = sp.zeros(4)
    G[0, 0] = determinant
    G[3, 3] = 1
    for i in range(2):
        for j in range(2):
            G[1 << i, 1 << j] = sp.expand((determinant * B.inv())[i, j])
    F = (E * G * E.conjugate().T).applyfunc(sp.simplify)

    # Positive square root on both COMPLETE even and odd 2-by-2 blocks.
    # The block formula sqrt(M)=(M+sqrt(det M)I)/sqrt(tr M+2sqrt(det M))
    # is exact for every positive Hermitian 2-by-2 matrix.
    sqrtF = sp.zeros(4)
    for indices in ((0, 3), (1, 2)):
        block = F.extract(indices, indices)
        root = (block + sp.sqrt(determinant) * sp.eye(2)) / sp.sqrt(sp.trace(block) + 2 * sp.sqrt(determinant))
        for i, row in enumerate(indices):
            for j, col in enumerate(indices):
                sqrtF[row, col] = root[i, j]
    fj = derivative_jet(F, parameter)
    rootj = derivative_jet(sqrtF, parameter)
    invrootj = inverse(rootj)
    for order in range(3):
        equal(f"rational_pair_sqrt:{pair_number}:{order}", mul(rootj, rootj)[order], fj[order])
        equal(f"rational_pair_inverse:{pair_number}:{order}", mul(rootj, invrootj)[order], sp.eye(4) if order == 0 else sp.zeros(4))
    for minor in range(1, 5):
        check(f"rational_pair_positive:{pair_number}:{minor}", rootj[0][:minor, :minor].det() > 0)
    check(f"rational_direction_commutator_fixture:{pair_number}",
          (bare * direction == direction * bare) if pair_number == 0
          else (bare * direction != direction * bare))
    check(f"rational_pair_direction:{pair_number}", all(v >= 0 for v in (sp.eye(2) - direction).eigenvals()))
    check(f"rational_pair_direction:{pair_number}:negative", all(v >= 0 for v in (sp.eye(2) + direction).eigenvals()))

    # Determine the ENTIRE conjugation matrix from complete four-state matrices.
    operators = c + [x.conjugate().T for x in c]
    coefficient_jets = [sp.zeros(4) for _ in range(3)]
    actual_jets = []
    for i, op in enumerate(operators):
        actual = mul(mul(invrootj, const(op)), rootj)
        actual_jets.append(actual)
        for order in range(3):
            for j, basis_op in enumerate(operators):
                coefficient_jets[order][i, j] = sp.trace(basis_op.conjugate().T * actual[order]) / 2
            reconstructed = sum((coefficient_jets[order][i, j] * operators[j] for j in range(4)), sp.zeros(4))
            equal(f"rational_full_pair_intertwiner:{pair_number}:{i}:{order}", reconstructed, actual[order])

    upper = sp.eye(4)
    lower = sp.eye(4)
    upper[:2, 2:] = A.conjugate().T
    lower[2:, :2] = A
    Bjet = derivative_jet(B, parameter)
    invBjet = inverse(Bjet)
    diagonal_jets = [sp.diag(Bjet[k], invBjet[k].T) for k in range(3)]
    Sj = [upper * diagonal_jets[k] * lower for k in range(3)]
    invSj = inverse(Sj)
    for order in range(3):
        equal(f"rational_nambu_sqrt:{pair_number}:{order}", mul(coefficient_jets, coefficient_jets)[order], invSj[order])
        equal(f"rational_nambu_hermitian:{pair_number}:{order}", coefficient_jets[order], coefficient_jets[order].conjugate().T)
    for minor in range(1, 5):
        check(f"rational_nambu_positive:{pair_number}:{minor}", coefficient_jets[0][:minor, :minor].det() > 0)

    # Freeze U only in this deliberately WRONG derivative, to detect the loss.
    sqrtG = sp.zeros(4)
    sqrtG[0, 0] = sp.sqrt(determinant)
    sqrtG[3, 3] = 1
    Godd = G.extract((1, 2), (1, 2))
    rootGodd = (Godd + sp.sqrt(determinant) * sp.eye(2)) / sp.sqrt(sp.trace(Godd) + 2 * sp.sqrt(determinant))
    for i in range(2):
        for j in range(2):
            sqrtG[1 << i, 1 << j] = rootGodd[i, j]
    sqrtGjet = derivative_jet(sqrtG, parameter)
    Ujet = mul(mul(invrootj, const(E)), sqrtGjet)
    inverse_sqrtB = (B + sp.sqrt(determinant) * sp.eye(2)).inv() * sp.sqrt(sp.trace(B) + 2 * sp.sqrt(determinant))
    inverse_sqrtBjet = derivative_jet(inverse_sqrtB, parameter)
    frozen = Ujet[0] * sum((inverse_sqrtBjet[1][0, j] * c[j] for j in range(2)), sp.zeros(4)) * Ujet[0].conjugate().T
    omitted = (actual_jets[0][1] - frozen).applyfunc(sp.simplify)
    witness = sp.simplify(sp.trace(omitted.conjugate().T * omitted))
    check(f"rational_polar_negative_control:{pair_number}", witness > 0)

    return {
        "F": fj,
        "sqrtF": rootj,
        "inv_sqrtF": invrootj,
        "S": Sj,
        "coefficient": coefficient_jets,
        "B_inverse": invBjet,
        "negative_control_squared_hilbert_schmidt": str(witness),
    }


def mod_matrix(matrix, prime, imag):
    result = np.zeros(matrix.shape, dtype=np.int64)
    for i in range(matrix.rows):
        for j in range(matrix.cols):
            real, imaginary = sp.expand_complex(matrix[i, j]).as_real_imag()
            real = sp.Rational(real)
            imaginary = sp.Rational(imaginary)
            result[i, j] = (int(real.p) * pow(int(real.q), -1, prime)
                            + imag * int(imaginary.p) * pow(int(imaginary.q), -1, prime)) % prime
    return result


def modular_complete_source_checks(pairs, full_jet, inverse_root_jet, c):
    records = []
    for prime in (1009, 1013):
        imag = next(v for v in range(prime) if v * v % prime == prime - 1)
        eye = np.eye(64, dtype=np.int64)
        zero = np.zeros((64, 64), dtype=np.int64)
        F = [mod_matrix(x, prime, imag) for x in full_jet]
        inverse_root = [mod_matrix(x, prime, imag) for x in inverse_root_jet]
        original = [mod_matrix(x, prime, imag) for x in c]

        def mm(left, right):
            return (left @ right) % prime

        def jm(left, right):
            return [mm(left[0], right[0]),
                    (mm(left[1], right[0]) + mm(left[0], right[1])) % prime,
                    (mm(left[2], right[0]) + 2 * mm(left[1], right[1]) + mm(left[0], right[2])) % prime]

        actual_ann = []
        actual_cre = []
        for mode in range(6):
            pair_number, local = divmod(mode, 2)
            cj = pairs[pair_number]["coefficient"]
            rows = []
            for order in range(3):
                mat = np.zeros((64, 64), dtype=np.int64)
                for column in range(4):
                    value = mod_matrix(sp.Matrix([[cj[order][local, column]]]), prime, imag)[0, 0]
                    other_mode = 2 * pair_number + column % 2
                    op = original[other_mode] if column < 2 else original[other_mode].T
                    mat = (mat + value * op) % prime
                rows.append(mat)
            actual_ann.append(rows)
            # Complex conjugation uses i -> -i, not transpose alone.
            adj_rows = []
            for order in range(3):
                mat = np.zeros((64, 64), dtype=np.int64)
                for column in range(4):
                    value = mod_matrix(sp.Matrix([[sp.conjugate(cj[order][local, column])]]), prime, imag)[0, 0]
                    other_mode = 2 * pair_number + column % 2
                    op = original[other_mode].T if column < 2 else original[other_mode]
                    mat = (mat + value * op) % prime
                adj_rows.append(mat)
            actual_cre.append(adj_rows)

        raw_ann = []
        raw_cre = []
        mapped_ann = []
        mapped_cre = []
        left = []
        right = []
        for subset in range(64):
            ra, rc = eye.copy(), eye.copy()
            ma, mc = [eye.copy(), zero.copy(), zero.copy()], [eye.copy(), zero.copy(), zero.copy()]
            for mode in range(6):
                if subset & (1 << mode):
                    ra = mm(ra, original[mode])
                    rc = mm(rc, original[mode].T)
                    ma = jm(ma, actual_ann[mode])
                    mc = jm(mc, actual_cre[mode])
            raw_ann.append(ra)
            raw_cre.append(rc)
            mapped_ann.append(ma)
            mapped_cre.append(mc)
            left.append(jm(jm(inverse_root, [ra, zero, zero]), F))
            right.append(jm([rc, zero, zero], inverse_root))
        for annihilation_subset in range(64):
            for creation_subset in range(64):
                direct = jm(left[annihilation_subset], right[creation_subset])
                mapped = jm(mapped_ann[annihilation_subset], mapped_cre[creation_subset])
                for order in range(3):
                    check(f"finite_field_complete_sources:{prime}:{annihilation_subset}:{creation_subset}:{order}",
                          np.array_equal(direct[order], mapped[order]))

        for i in range(6):
            for j in range(6):
                contact = jm(actual_ann[j], actual_cre[i])
                reverse = jm(actual_cre[i], actual_ann[j])
                for order in range(3):
                    if i // 2 == j // 2:
                        expected = -pairs[i // 2]["B_inverse"][order][j % 2, i % 2]
                    else:
                        expected = sp.Integer(0)
                    scalar = mod_matrix(sp.Matrix([[expected]]), prime, imag)[0, 0]
                    check(f"finite_field_complete_contacts:{prime}:{i}:{j}:{order}",
                          np.array_equal((-contact[order] - reverse[order]) % prime, scalar * eye % prime))
        records.append({"prime": prime, "image_of_i": imag, "fock_states": 64,
                        "source_coefficients": 4096, "ordinary_derivative_orders": [0, 1, 2],
                        "matrix_equalities": 4096 * 3 + 6 * 6 * 3})
    return records


def run():
    source_registry = json.loads((HERE / "source_registry.json").read_text())
    for entry in source_registry["sources"]:
        data = (HERE / entry["local_path"]).read_bytes()
        equal("source_pin:bytes:" + entry["local_path"], len(data), entry["bytes"])
        equal("source_pin:sha256:" + entry["local_path"], hashlib.sha256(data).hexdigest(), entry["sha256"])
        equal("source_pin:git_blob:" + entry["local_path"], hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(), entry["git_blob"])

    # Rational verification of every rounded analytic constant in (19).
    check("analytic_constants:first", 4 * sp.Rational(18145, 2591) < 36)
    check("analytic_constants:second", 16 * sp.Integer(2592)**2 * 18145 < 121 * sp.Integer(2591)**3)
    check("analytic_constants:cross", 4 * sp.Rational(18145, 2591) < 29)
    equal("analytic_constants:cubic_first", 6 * 3, 18)
    equal("analytic_constants:cubic_second", 11 * 3 + 29 * 3 * 2, 207)

    directions = [sp.eye(2), sp.diag(sp.Rational(1, 2), -sp.Rational(1, 4)),
                  sp.Matrix([[sp.Rational(1, 5), -sp.Rational(2, 5)],
                             [-sp.Rational(2, 5), sp.Rational(1, 3)]])]
    phases = [sp.Integer(1), sp.I, sp.Rational(3, 5) + sp.I * sp.Rational(4, 5)]
    pairs = []
    for i in range(3):
        pairs.append(make_pair(i, phases[i], directions[i]))
        print(f"Exact noncommuting polar pair {i + 1}/3 checked.", flush=True)

    F, root, inverse_root = pairs[0]["F"], pairs[0]["sqrtF"], pairs[0]["inv_sqrtF"]
    for pair in pairs[1:]:
        F, root, inverse_root = kron(pair["F"], F), kron(pair["sqrtF"], root), kron(pair["inv_sqrtF"], inverse_root)
    c = fermions(6)
    print("Complete six-mode density and its two square-root derivatives constructed.", flush=True)
    for i in range(6):
        for j in range(6):
            equal(f"rational_six_mode_car:ann:{i}:{j}", c[i] * c[j] + c[j] * c[i], sp.zeros(64))
            equal(f"rational_six_mode_car:mixed:{i}:{j}", c[i] * c[j].T + c[j].T * c[i], sp.eye(64) if i == j else sp.zeros(64))

    # Full rational 64-state intertwining, both derivatives, every original mode.
    for mode in range(6):
        pair_number, local = divmod(mode, 2)
        coefficient = pairs[pair_number]["coefficient"]
        direct = mul(mul(inverse_root, const(c[mode])), root)
        for order in range(3):
            expected = sp.zeros(64)
            for column in range(4):
                other = 2 * pair_number + column % 2
                expected += coefficient[order][local, column] * (c[other] if column < 2 else c[other].T)
            equal(f"rational_six_mode_intertwiner:{mode}:{order}", direct[order], expected)
        print(f"Exact full 64-state differentiated source mode {mode + 1}/6 checked.", flush=True)

    finite_fields = modular_complete_source_checks(pairs, F, inverse_root, c)
    return {
        "schema_version": 1,
        "claim": "Complete polar source-map first and second mass derivatives; thermal covariance unbounded here.",
        "scientific_parent": source_registry["scientific_parent"],
        "actual_ai_system": "ChatGPT, GPT-6 Astra Pro",
        "author": "/root/b08_connected_mass",
        "human_operator": "Li Botao",
        "verification_scope": {
            "rational": "Full 64-state CAR and ordinary differentiated polar intertwiners; complete two-mode square roots and noncommuting directions; exact rounded constants and source pins.",
            "finite_fields": "Every one of 4096 coherent source coefficients, including saturation, and derivative orders 0,1,2, over each declared prime; not a rational identity certificate for those 4096 coefficients.",
            "not_claimed": ["Wilson gauge integration", "signal-scale interacting covariance", "B08 closure", "formal proof-assistant verification"],
        },
        "finite_fields": finite_fields,
        "frozen_polar_negative_controls_squared_hilbert_schmidt": [p["negative_control_squared_hilbert_schmidt"] for p in pairs],
        "check_counts": dict(sorted(COUNTS.items())),
        "declared_checks_total": sum(COUNTS.values()),
        "accepted_wilson_score": 40,
        "b08_status": "open",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run()
    certificate = HERE / "polar_source_mass_derivatives_certificate.json"
    if args.check:
        expected = json.loads(certificate.read_text())
        if result != expected:
            raise AssertionError("Certificate differs from exact replay")
        print(f"PASS: {result['declared_checks_total']} declared checks; exact rational full-mode derivatives and complete finite-field source coefficients.")
    else:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print(f"WROTE: {result['declared_checks_total']} declared checks; B08 remains open.")


if __name__ == "__main__":
    main()
