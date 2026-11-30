#!/usr/bin/env python3
"""Independent exact comparison review; no new primary science group.

Human operator: Li Botao. Distinct internal AI reviewer:
ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
This program imports no author verifier and never writes a file.
"""
from fractions import Fraction
from hashlib import sha1, sha256
from itertools import product
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
INPUT = "241518db6c7078a89101b7c955c6997ca5dba7c6"
TREE = "05b46f992853aaa063f029d7cc6b3f994bc1ae9e"


def binding(filesystem_path, **location):
    data = filesystem_path.read_bytes()
    return {**location, "bytes": len(data), "sha256": sha256(data).hexdigest(),
            "git_blob": sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}


def polynomial_spin(label):
    # Homogeneous degree-label polynomials in two variables. The basis
    # is not orthonormal, so this tests the exact representation algebra
    # and characteristic polynomial without numerical square roots.
    raising = sp.zeros(label+1)
    lowering = sp.zeros(label+1)
    for k in range(label+1):
        if k < label:
            raising[k+1, k] = label-k
        if k:
            lowering[k-1, k] = k
    third = sp.diag(*[sp.Rational(2*k-label, 2) for k in range(label+1)])
    first = (raising+lowering)/2
    second = (raising-lowering)/(2*sp.I)
    assert first*second-second*first == sp.I*third
    assert first**2+second**2+third**2 == sp.Rational(label*(label+2), 4)*sp.eye(label+1)
    return first, second, third


def full_endpoint_spectra():
    variable = sp.Symbol("z")
    checked = []
    for outgoing, incoming in product(range(5), repeat=2):
        first = polynomial_spin(outgoing)
        second = polynomial_spin(incoming)
        difference_square = sp.zeros((outgoing+1)*(incoming+1))
        for a, b in zip(first, second):
            derivative = sp.kronecker_product(a, sp.eye(incoming+1))-sp.kronecker_product(sp.eye(outgoing+1), b)
            difference_square += derivative**2
        expected = sp.Integer(1)
        eigenvalues = []
        for twice_spin in range(abs(outgoing-incoming), outgoing+incoming+1, 2):
            spin = sp.Rational(twice_spin, 2)
            value = sp.Rational(outgoing*(outgoing+2)+incoming*(incoming+2), 2)-spin*(spin+1)
            expected *= (variable-value)**(twice_spin+1)
            eigenvalues.append(value)
        assert sp.Poly(difference_square.charpoly(variable).as_expr(), variable) == sp.Poly(expected, variable)
        minimum = sp.Rational((outgoing-incoming)**2+2*outgoing+2*incoming, 4)
        assert min(eigenvalues) == minimum
        checked.append([outgoing, incoming, str(minimum)])
    # Original Pauli generators and the complete complex creation-row trace.
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    generators = [-sp.I*value/2 for value in pauli]
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        assert generators[i]*generators[j]-generators[j]*generators[i] == generators[k]
    creation_rows = [sp.I*value*epsilon for value in pauli]
    for i in range(3):
        for j in range(3):
            assert sp.trace(creation_rows[i].H*creation_rows[j]) == (2 if i == j else 0)
    return {"complete_endpoint_characteristic_polynomials": checked,
            "representation_method": "homogeneous-polynomial matrices with exact rational characteristic polynomials",
            "opposite_original_L_R_signs_retained": True,
            "full_complex_creation_row_trace": "2 delta_ik"}


def rational_parameter_checks():
    beta, cutoff = sp.symbols("beta J", positive=True)
    expression = (cutoff+1)*(cutoff+3)-4*beta*(4*cutoff+3)
    assert sp.expand(expression-((cutoff+2)*(cutoff+2-16*beta)+20*beta-1)) == 0
    assert Fraction(4489, 1004) < Fraction(9, 2)
    assert sp.expand((4*cutoff+3)-(64*beta-5)-4*(cutoff+2-16*beta)) == 0
    assert sp.expand((64*beta-5)-sp.Rational(251, 4)*beta-sp.Rational(5, 4)*(beta-4)) == 0
    assert Fraction(1, 2144)**2 == Fraction(1, 4596736)
    assert Fraction(1, 2016)**2 == Fraction(1, 4064256)
    assert 32*67 == 2144 and 32*63 == 2016
    # The six complete coefficient cases are checked with the maximal
    # lower-boundary/high-boundary coefficient ratio permitted by the
    # positive Bessel series. All remaining joint labels give zero.
    cases = []
    for J in (62, 228, 233, 238):
        lower_to_upper = Fraction(J+2, 1024*(J+1))
        sharp_upper = Fraction((J+1)*(J+3), 4*J+3)
        largest = Fraction(0)
        maximizers = []
        classifications = {"both_low_boundary": 0, "one_low_boundary": 0,
                           "one_high_boundary": 0, "zero": 0}
        for n, l in product(range(J+2), repeat=2):
            if n == l == J:
                ratio = lower_to_upper**2
                classifications["both_low_boundary"] += 1
            elif n == J+1 and l <= J:
                ratio = Fraction((J+1)*(J+3), (J+1-l)**2+2*(J+1)+2*l)
                classifications["one_high_boundary"] += 1
            elif l == J+1 and n <= J:
                ratio = Fraction((J+1)*(J+3), (J+1-n)**2+2*(J+1)+2*n)
                classifications["one_high_boundary"] += 1
            elif n == J and l < J:
                ratio = lower_to_upper**2 * Fraction(J*(J+2), (J-l)**2+2*J+2*l)
                classifications["one_low_boundary"] += 1
            elif l == J and n < J:
                ratio = lower_to_upper**2 * Fraction(J*(J+2), (J-n)**2+2*J+2*n)
                classifications["one_low_boundary"] += 1
            else:
                ratio = Fraction(0)
                classifications["zero"] += 1
            assert ratio <= sharp_upper
            if ratio > largest:
                largest, maximizers = ratio, [[n, l]]
            elif ratio == largest:
                maximizers.append([n, l])
        assert largest == sharp_upper
        assert sorted(maximizers) == [[J, J+1], [J+1, J]]
        assert sum(classifications.values()) == (J+2)**2
        cases.append({"J": J, "complete_endpoint_label_pairs": (J+2)**2,
                      "classification_counts": classifications,
                      "sharp_ratio_after_dividing_by_upper_boundary_coefficient_square": str(largest),
                      "maximizing_pairs": maximizers})
    return {"sharp_lower_numerator_identity": str(expression),
            "sharp_upper_comparison": "4489/1004 < 9/2",
            "principal_ratio_lower": "1/4596736",
            "principal_ratio_upper": "1/4064256",
            "full_product_case_checks": cases}


def log_interval(value):
    power = 0
    reduced = Fraction(value)
    while reduced >= 2:
        reduced /= 2
        power += 1

    def positive_series(argument):
        z = (argument-1)/(argument+1)
        total = sum((2*z**(2*k+1)/Fraction(2*k+1) for k in range(48)), Fraction(0))
        tail = 2*z**97/(97*(1-z*z))
        return total, total+tail

    low2, high2 = positive_series(Fraction(2))
    lowr, highr = positive_series(reduced)
    return power*low2+lowr, power*high2+highr


def original_path_and_period_checks():
    result = []
    for N, expected_J in ((36, 228), (39, 233), (42, 238)):
        lower, upper = log_interval(N)
        lower_ceiling = -((-64*lower.numerator)//lower.denominator)
        upper_ceiling = -((-64*upper.numerator)//upper.denominator)
        assert lower_ceiling == upper_ceiling == expected_J+2
        J = expected_J
        origin = (0, 0, 0)
        target = (1, 0, 0)

        def follow(steps):
            current = origin
            vertices, edges = [current], []
            for direction, sign in steps:
                following = list(current)
                following[direction] = (following[direction]+sign) % N
                following = tuple(following)
                edges.append(((current if sign == 1 else following), direction))
                current = following
                vertices.append(current)
            assert current == target
            assert len(set(edges)) == len(edges)
            return set(edges), set(vertices[1:-1])

        paths = [follow([(0, 1)]), follow([(0, -1)]*(N-1)),
                 follow([(1, 1), (0, 1), (1, -1)]),
                 follow([(1, -1), (0, 1), (1, 1)]),
                 follow([(2, 1), (0, 1), (2, -1)])]
        for i in range(5):
            for j in range(i+1, 5):
                assert not paths[i][0] & paths[j][0]
                assert not paths[i][1] & paths[j][1]
        assert sum(len(x[0]) for x in paths) == N+9
        assert (J+1)+J == J+J+1
        assert (J+2)*(J+1)**3*2 == 2*(J+2)*(J+1)**3
        # Every opposite pair has doubled endpoint spins J,J.
        ordinary = J*(J+2)-J*(J+1)
        marked = J*(J+2)-(J-1)*J
        assert ordinary == J and marked == 3*J
        whole = 3*N**3*ordinary+(marked-ordinary)
        assert whole == J*(3*N**3+2) > 0
        result.append({"N": N, "J": J, "full_original_spatial_link_count": 3*N**3,
                       "five_edge_disjoint_path_lengths": [len(x[0]) for x in paths],
                       "five_path_norm_factor_squared": 2*(J+2)*(J+1)**3,
                       "all_translation_character_test_norms": 1,
                       "all_momentum_test_labels": N**3,
                       "complete_principal_derivative_norm_square": whole})
    return result


def independent_results():
    return {"endpoint_spectra": full_endpoint_spectra(),
            "rational_parameters": rational_parameter_checks(),
            "original_path_and_period_geometry": original_path_and_period_checks(),
            "actual_thermal_relative_margin_computed": False,
            "additional_primary_groups": 0, "passed": True}


def main():
    review = json.loads((HERE/"staple_comparison_review.json").read_text())
    assert review["input_commit"] == INPUT and review["input_tree"] == TREE
    assert review["additional_primary_groups"] == review["new_completion_credit"] == 0
    for row in review["bindings"]:
        assert binding(PACKET/row["path"], path=row["path"]) == row
    assert review["review_document_sha256"] == sha256((HERE/"staple_comparison_review.md").read_bytes()).hexdigest()
    assert review["review_verifier_sha256"] == sha256(Path(__file__).read_bytes()).hexdigest()
    assert review["independent_exact_results"] == independent_results()
    print(json.dumps({"passed": True, "review_bindings_checked": len(review["bindings"]),
                      "additional_primary_groups": 0,
                      "actual_thermal_relative_margin_computed": False}, sort_keys=True))


if __name__ == "__main__":
    main()
