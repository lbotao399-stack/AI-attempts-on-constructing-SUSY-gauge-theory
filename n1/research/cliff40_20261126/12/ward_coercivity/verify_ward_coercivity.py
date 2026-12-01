#!/usr/bin/env python3
"""Exact full-spinor local Ward coefficient conditioning.

All arithmetic is in Q(i).  This verifies the finite coefficient map,
its complete matrix certificate, and the stated negative controls.
It does not supply a physical Ward norm or an RG contraction theorem.
Run --write to generate the two certificates; run --check to replay
and require byte-for-byte equality.  The source registry is checked
against the actual repository files before either operation.
"""

from __future__ import annotations

import argparse
import hashlib
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import sys

import sympy as s


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
PLANES = tuple(combinations(range(4), 2))
GAUGE_PAIRS = tuple(combinations_with_replacement(range(6), 2))
MOMENTA = tuple(combinations_with_replacement(range(4), 2))
KINETIC_WORDS = tuple((mu,) for mu in range(4)) + PLANES
MASS_WORDS = ((),) + tuple(combinations(range(4), 3)) + ((0, 1, 2, 3),)
ANCHORS = (21, 5)  # gamma_0 in derivative direction 0; normalized (01,23).
MAIN = "aac65b7e7e20d09d761487254c62fb962c06301c"
PROBE_PATH = (
    "n1/research/stage40_connected_20261124/extraction/"
    "finite_cutoff_gauge_probes_certificate.json"
)


def rational(value):
    value = s.Rational(value)
    return str(value.p) if value.q == 1 else f"{value.p}/{value.q}"


def sparse(matrix):
    entries = []
    for row, column, value in sorted(
        (row, column, value)
        for (row, column), value in s.SparseMatrix(matrix).todok().items()
    ):
        real, imag = s.expand(value).as_real_imag()
        entries.append([row, column, rational(real), rational(imag)])
    return {"shape": list(matrix.shape), "default": "0", "entries": entries}


def dense_rational(matrix):
    return [[rational(matrix[i, j]) for j in range(matrix.cols)]
            for i in range(matrix.rows)]


def json_bytes(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def clifford_data():
    # Literal source representation: verify_wilson_ward.py::clifford_data.
    pauli = (s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    gamma = (s.kronecker_product(pauli[2], s.eye(2)),) + tuple(
        -s.kronecker_product(pauli[1], matrix) for matrix in pauli
    )
    charge = s.kronecker_product(pauli[0], s.I * pauli[1])
    assert charge.T == -charge and charge.H * charge == s.eye(4)
    for mu, nu in product(range(4), repeat=2):
        assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == (
            2 * s.eye(4) if mu == nu else s.zeros(4)
        )
    assert all(matrix.H == matrix for matrix in gamma)
    assert all(matrix.T * charge == -charge * matrix for matrix in gamma)
    return gamma, charge


def word_matrix(gamma, word):
    answer = s.eye(4)
    for mu in word:
        answer *= gamma[mu]
    return answer


def complete_clifford_checks(gamma, charge):
    words = tuple(word for length in range(5)
                  for word in combinations(range(4), length))
    matrices = [word_matrix(gamma, word) for word in words]
    for i, j in product(range(16), repeat=2):
        assert s.trace(matrices[i].H * matrices[j]) == (4 if i == j else 0)
    for word, matrix in zip(words, matrices):
        length = len(word)
        assert (charge * matrix).T == (
            -(-1) ** (length * (length + 1) // 2) * charge * matrix
        )
        assert sum((g * matrix * g for g in gamma), s.zeros(4)) == (
            (-1) ** length * (4 - 2 * length) * matrix
        )
    # Complete symmetric Fierz tensor, all four open spinor positions.
    vector = [charge * matrix for matrix in gamma]
    checked = 0
    for a, b, c, d in product(range(4), repeat=4):
        residual = sum(matrix[a, b] * matrix[c, d]
                       + matrix[a, c] * matrix[b, d]
                       + matrix[a, d] * matrix[b, c] for matrix in vector)
        assert s.expand(residual) == 0
        checked += 1
    return {"complete_clifford_words": 16, "fierz_tensor_entries": checked}


def flatten_symbol(data):
    answer = s.zeros(640, 1)
    for (nu, monomial), matrix in data.items():
        start = (nu * 10 + MOMENTA.index(monomial)) * 16
        for spin_entry, value in enumerate(matrix):
            answer[start + spin_entry] += value
    return answer


def coupled_matrix(gamma):
    columns = []
    labels = []
    for ai, bi in GAUGE_PAIRS:
        data = {}
        for a, b in ((ai, bi),) if ai == bi else ((ai, bi), (bi, ai)):
            a0, a1 = PLANES[a]
            b0, b1 = PLANES[b]
            for nu, pa, sign in ((a1, a0, 1), (a0, a1, -1)):
                for pb, matrix in ((b0, gamma[b1]), (b1, -gamma[b0])):
                    key = (nu, tuple(sorted((pa, pb))))
                    data[key] = data.get(key, s.zeros(4)) + sign * matrix
        columns.append(flatten_symbol(data))
        labels.append({"sector": "normalized gauge", "planes":
                       [list(PLANES[ai]), list(PLANES[bi])]})
    for rho in range(4):
        for word in KINETIC_WORDS:
            matrix = word_matrix(gamma, word)
            data = {}
            for a0, a1 in PLANES:
                for nu, pa, sign in ((a1, a0, 1), (a0, a1, -1)):
                    key = (nu, tuple(sorted((pa, rho))))
                    data[key] = data.get(key, s.zeros(4)) + (
                        sign * gamma[a0] * gamma[a1] * matrix
                    )
            columns.append(flatten_symbol(data))
            labels.append({"sector": "kinetic", "derivative": rho,
                           "clifford_word": list(word)})
    return s.Matrix.hstack(*columns), labels


def mass_matrix(gamma):
    columns = []
    for word in MASS_WORDS:
        matrix = word_matrix(gamma, word)
        columns.append(s.Matrix.vstack(*[
            (gamma[mu] * gamma[nu] * matrix).reshape(16, 1)
            for mu, nu in PLANES
        ]))
    return s.Matrix.hstack(*columns)


def gram_components(gram):
    remaining = set(range(gram.rows))
    result = []
    while remaining:
        todo = [min(remaining)]
        component = set(todo)
        while todo:
            i = todo.pop()
            for j in remaining:
                if j not in component and gram[i, j] != 0:
                    component.add(j)
                    todo.append(j)
        remaining -= component
        result.append(sorted(component))
    return result


def block_certificate(gram, columns):
    result = []
    for component in gram_components(gram):
        block = gram.extract(component, component)
        inverse = block.inv()
        assert block * inverse == s.eye(len(component))
        assert inverse * block == s.eye(len(component))
        result.append({
            "coupled_column_indices": [columns[i] for i in component],
            "gram": dense_rational(block),
            "determinant": rational(block.det()),
            "leading_principal_determinants": [
                rational(block[:i, :i].det()) for i in range(1, len(component) + 1)
            ],
            "inverse": dense_rational(inverse),
            "inverse_absolute_row_sums": [
                rational(sum(abs(inverse[i, j]) for j in range(len(component))))
                for i in range(len(component))
            ],
        })
        assert all(s.Rational(value) > 0
                   for value in result[-1]["leading_principal_determinants"])
    return result


def full_color_matrix(coupled, mass):
    # Full three-adjoint-color response, not a selected color slice.
    # Row order: (mass plane OR kinetic nu/monomial, color of A,
    #            open xi spinor, color of chi, chi spinor).
    physical = s.MutableSparseMatrix(6624, 68, {})
    for matrix, rows_before, columns_before in ((mass, 0, 1), (coupled, 864, 7)):
        for (row, column), value in s.SparseMatrix(matrix).todok().items():
            group, entry = divmod(row, 16)
            spin_row, spin_column = divmod(entry, 4)
            for color in range(3):
                physical_row = (rows_before + group * 144
                                + (4 * color + spin_row) * 12
                                + 4 * color + spin_column)
                physical[physical_row, columns_before + column] = value
    common_gram = s.diag(s.zeros(1), mass.H * mass, coupled.H * coupled)
    assert physical.H * physical == 3 * common_gram
    return physical


def fourth_order_clover_control():
    source = json.loads((REPO / PROBE_PATH).read_text())
    probe = source["probes"][-1]
    assert probe["degree"] == 4
    links = {(tuple(x), mu): coefficient for x, mu, coefficient in probe["links"]}
    period = source["period"]

    def move(x, mu, sign):
        y = list(x)
        y[mu] = (y[mu] + sign) % period
        return tuple(y)

    def flux(x, mu, nu):
        return (links.get((x, mu), 0)
                + links.get((move(x, mu, 1), nu), 0)
                - links.get((move(x, nu, 1), mu), 0)
                - links.get((x, nu), 0))

    total = 0
    for x in product(range(period), repeat=4):
        linear, cubic = [], []
        for mu, nu in PLANES:
            leaves = [flux(y, mu, nu) for y in (
                x, move(x, mu, -1), move(move(x, mu, -1), nu, -1),
                move(x, nu, -1))]
            linear.append(sum(leaves))
            cubic.append(sum(value ** 3 for value in leaves))
        for a, b, sign in ((0, 5, 1), (1, 4, -1), (2, 3, 1)):
            total += sign * (linear[a] * cubic[b] + cubic[a] * linear[b])
    response = s.Rational(total, 768)
    assert response == s.Rational(-13, 128)
    assert rational(response) == source["fourth_theta_response"]
    return {"physical_period": period, "probe_serial": probe["serial"],
            "raw_fourth_numerator": total, "fourth_theta_response": rational(response)}


def finite_probe_mismatch_control(coupled):
    """Full covariant irrelevant operator, evaluated by the actual C13 probes.

    The operator is sum_x tr[(U_(x,0) F_01(x+0) U_(x,0)^(-1)-F_01(x))^2].
    Its bulk engineering degree is six. The Abelian source probes are exact
    coefficient tests of this full operator; they are not a field restriction.
    """
    source = json.loads((REPO / PROBE_PATH).read_text())
    period = source["period"]
    sites = tuple(product(range(period), repeat=4))

    def move(x, mu, sign):
        y = list(x)
        y[mu] = (y[mu] + sign) % period
        return tuple(y)

    responses = []
    for probe in source["probes"]:
        links = {(tuple(x), mu): coefficient for x, mu, coefficient in probe["links"]}

        def flux(x):
            return (links.get((x, 0), 0)
                    + links.get((move(x, 0, 1), 1), 0)
                    - links.get((move(x, 1, 1), 0), 0)
                    - links.get((x, 1), 0))

        linear, cubic = {}, {}
        for x in sites:
            leaves = [flux(y) for y in (
                x, move(x, 0, -1), move(move(x, 0, -1), 1, -1),
                move(x, 1, -1))]
            linear[x] = sum(leaves)
            cubic[x] = sum(value ** 3 for value in leaves)
        if probe["degree"] == 2:
            response = -s.Rational(1, 32) * sum(
                (linear[move(x, 0, 1)] - linear[x]) ** 2 for x in sites
            )
        else:
            assert probe["degree"] == 4
            response = s.Rational(1, 384) * sum(
                (linear[move(x, 0, 1)] - linear[x])
                * (cubic[move(x, 0, 1)] - cubic[x]) for x in sites
            )
        responses.append(response)
    inverse = s.Matrix([[s.Rational(value) for value in row]
                        for row in source["inverse_response_matrix"]])
    coefficients = inverse * s.Matrix(responses)
    normalized = s.zeros(61, 1)
    for i, (a, b) in enumerate(GAUGE_PAIRS):
        normalized[i] = -coefficients[i] / (1 if a == b else 2)
    response = coupled * normalized
    norm_squared = s.factor((response.H * response)[0])
    assert norm_squared > 0
    return {
        "operator": "sum_x tr_2[(U_(x,0) F_01(x+0) U_(x,0)^(-1)-F_01(x))^2]",
        "physical_period": period,
        "bulk_engineering_degree": 6,
        "bulk_dimension_four_Ward_response": "zero",
        "coupling_used_only_for_coefficient_normalization_in_this_control": "g=1",
        "all_twenty_one_actual_probe_responses": list(map(rational, responses)),
        "all_twenty_one_finite_extracted_gauge_coefficients": list(map(rational, coefficients)),
        "finite_extracted_dimension_four_response_squared_norm": rational(norm_squared),
        "therefore_full_remainder_response_must_be_retained": True,
    }


def check_sources():
    registry = json.loads((HERE / "source_registry.json").read_text())
    assert registry["input_main"] == MAIN
    for source in registry["sources"]:
        content = (REPO / source["path"]).read_bytes()
        blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        assert blob == source["git_blob_sha1"], source["path"]
        assert hashlib.sha256(content).hexdigest() == source["sha256"], source["path"]
    return len(registry["sources"])


def calculate():
    checked_sources = check_sources()
    gamma, charge = clifford_data()
    clifford = complete_clifford_checks(gamma, charge)
    coupled, labels = coupled_matrix(gamma)
    mass = mass_matrix(gamma)
    gram = coupled.H * coupled
    assert mass.H * mass == 24 * s.eye(6)
    canonical, theta = s.zeros(61, 1), s.zeros(61, 1)
    for i, (a, b) in enumerate(GAUGE_PAIRS):
        if a == b:
            canonical[i] = 1
    for rho in range(4):
        canonical[21 + 10 * rho + rho] = 1
    for pair, sign in (((0, 5), 1), ((1, 4), -1), ((2, 3), 1)):
        theta[GAUGE_PAIRS.index(pair)] = sign
    assert coupled * canonical == s.zeros(640, 1)
    assert coupled * theta == s.zeros(640, 1)
    keep = [i for i in range(61) if i not in ANCHORS]
    anchored = coupled[:, keep]
    anchored_gram = anchored.H * anchored
    inverse = anchored_gram.inv()
    assert inverse * anchored_gram == s.eye(59)
    assert anchored_gram * inverse == s.eye(59)
    assert coupled.rank() == 59
    row_sums = [sum(abs(inverse[i, j]) for j in range(59)) for i in range(59)]
    assert max(row_sums) == s.Rational(13, 48)
    assert max(inverse[i, i] for i in range(59)) == s.Rational(3, 32)
    assert s.trace(inverse) == s.Rational(20641, 10920)
    # Exact left inverse on ALL sixty-one columns, with both anchors retained.
    difference = s.eye(61)
    difference[:, ANCHORS[0]] -= canonical
    difference[:, ANCHORS[1]] -= theta
    assert inverse * anchored.H * coupled == difference[keep, :]
    assert difference[ANCHORS[0], :] == s.zeros(1, 61)
    assert difference[ANCHORS[1], :] == s.zeros(1, 61)
    physical = full_color_matrix(coupled, mass)
    blocks = block_certificate(anchored_gram, keep)
    gauge_only = canonical.copy()
    gauge_only[21:, :] = s.zeros(40, 1)
    wrong_relative = coupled * gauge_only
    assert wrong_relative != s.zeros(640, 1)
    omitted_kinetic = 21 + 4  # derivative 0, Clifford gamma_0 gamma_1.
    assert (coupled[:, omitted_kinetic].H * coupled[:, omitted_kinetic])[0] == 48
    finite_probe_mismatch = finite_probe_mismatch_control(coupled)
    matrix_data = {
        "schema": "full-ward-coefficient-matrices-v1", "input_main": MAIN,
        "arithmetic": "exact rational real and imaginary parts; omitted entries equal zero",
        "spinor_matrices": {"gamma": [sparse(matrix) for matrix in gamma],
                            "charge": sparse(charge)},
        "plane_order": PLANES, "momentum_monomials": MOMENTA,
        "coupled_columns": labels,
        "coupled_rows": {"order": "nu, momentum monomial, open spin row, spin column",
                         "nu": [0, 1, 2, 3], "spin_shape": [4, 4]},
        "coupled_matrix": sparse(coupled),
        "mass_clifford_words": MASS_WORDS,
        "mass_rows": {"order": "plane, open spin row, spin column", "spin_shape": [4, 4]},
        "mass_matrix": sparse(mass),
        "full_color_rows": "sector group, gauge color, open spin row, Majorana color, spin column",
        "full_color_columns": "vacuum, all six mass words, all sixty-one coupled columns",
        "full_color_matrix": sparse(physical),
        "full_color_gram_is_three_times_common_gram": True,
        "coupled_gram": sparse(gram), "canonical_kernel": sparse(canonical),
        "orientation_odd_kernel": sparse(theta), "anchor_columns": ANCHORS,
        "kept_difference_columns": keep, "anchored_gram_inverse": sparse(inverse),
        "anchored_gram_blocks": blocks,
        "finite_probe_mismatch_control": finite_probe_mismatch,
    }
    certificate = {
        "schema": "ward-coercivity-certificate-v1", "input_main": MAIN,
        "human_operator": "Li Botao", "ai_author": "ChatGPT, GPT-6 Astra Pro, odd_calendar agent",
        "issue": 146, "frozen_gate": "C15", "scientific_credit_claimed": False,
        "source_files_checked": checked_sources, "clifford": clifford,
        "operator_counts": {"vacuum": 1, "mass": 6, "kinetic": 40, "gauge": 21, "total": 68},
        "coupled_shape": [640, 61], "coupled_rank": 59,
        "mass_shape": [96, 6], "mass_gram": "24 I_6",
        "full_adjoint_shape": [6624, 68], "full_adjoint_rank": 65,
        "retained_kernel_dimension": 3,
        "anchored_inverse_absolute_row_sum_maximum": rational(max(row_sums)),
        "anchored_inverse_diagonal_maximum": "3/32",
        "anchored_inverse_trace": rational(s.trace(inverse)),
        "mass_squared_norm_constant": "1/24",
        "complete_coefficient_reconstruction_residual": "zero",
        "both_inverse_residuals": "zero",
        "gram_block_sizes": [len(block["coupled_column_indices"]) for block in blocks],
        "negative_controls": {
            "gauge_without_matching_kinetic_response_squared_norm":
                rational((wrong_relative.H * wrong_relative)[0]),
            "omitted_gamma01_derivative0_response_squared_norm": "48",
            "each_omitted_mass_word_response_squared_norm": "24",
            "canonical_scaling_is_invisible_but_retained": True,
            "orientation_odd_coefficient_is_invisible_but_retained": True,
            "vacuum_is_invisible_but_retained": True,
            "finite_clover_orientation_odd_is_not_an_exact_topological_constant":
                fourth_order_clover_control(),
            "finite_extraction_does_not_equal_bulk_engineering_extraction": {
                "bulk_dimension_four_Ward_response": "zero",
                "finite_extracted_dimension_four_response_squared_norm":
                    finite_probe_mismatch["finite_extracted_dimension_four_response_squared_norm"],
                "all_probe_responses_and_coefficients": "ward_matrix_data.json",
            },
        },
        "scope": "Exact local coefficient conditioning, conditional on complete Ward and remainder response admission; no physical contraction or mass tuning supplied.",
    }
    matrix_bytes = json_bytes(matrix_data)
    certificate["matrix_data_sha256"] = hashlib.sha256(matrix_bytes).hexdigest()
    return matrix_bytes, json_bytes(certificate), certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    matrix_bytes, certificate_bytes, result = calculate()
    for name, content in (("ward_matrix_data.json", matrix_bytes),
                          ("ward_coercivity_certificate.json", certificate_bytes)):
        path = HERE / name
        if args.write:
            path.write_bytes(content)
        else:
            assert path.read_bytes() == content, f"Certificate byte mismatch: {name}"
    print(json.dumps({key: result[key] for key in (
        "coupled_shape", "coupled_rank", "full_adjoint_shape", "full_adjoint_rank",
        "anchored_inverse_absolute_row_sum_maximum", "anchored_inverse_diagonal_maximum",
        "mass_squared_norm_constant", "gram_block_sizes", "matrix_data_sha256")}, indent=2))
    print("All exact identities and negative controls passed; certificate bytes match." if args.check
          else "All exact identities and negative controls passed; certificate files written.")


if __name__ == "__main__":
    main()
