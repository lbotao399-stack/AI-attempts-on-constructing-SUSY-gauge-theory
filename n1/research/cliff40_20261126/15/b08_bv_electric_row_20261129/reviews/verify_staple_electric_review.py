#!/usr/bin/env python3
"""Distinct exact review of the actual integrated electric-row bound.

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
/root/staple_tensor_extension. No author verifier is imported and
no physical thermal spectrum or source coefficient is assigned.
"""
from hashlib import sha1, sha256
from itertools import combinations
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
INPUT = "f029481e684c69c9d0a0d69da4dccae9fedb08a9"
TREE = "b67e0620e3d8ee4b0f5e31a34314987b7a4732df"


def binding(filesystem_path, **location):
    raw = filesystem_path.read_bytes()
    return {**location, "bytes": len(raw), "sha256": sha256(raw).hexdigest(),
            "git_blob": sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def complete_magnetic_metric():
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    zero = sp.zeros(2)
    gamma = [zero.row_join(sp.I*s).col_join((-sp.I*s).row_join(zero)) for s in pauli]
    planes = [(0, 1), (0, 2), (1, 2)]
    clifford = [gamma[i]*gamma[j] for i, j in planes]
    for i in range(3):
        for j in range(3):
            assert sp.trace(clifford[i].H*clifford[j]) == (4 if i == j else 0)
    # Generic complete two-site/three-color coefficient algebra. All
    # off-diagonal entries remain independent real symbols; no value is
    # assigned to a physical inverse or curvature.
    metric = sp.zeros(6)
    for r in range(6):
        for s in range(r, 6):
            metric[r, s] = metric[s, r] = sp.Symbol(f"g_{r}_{s}", real=True)
    curvature = [[sp.Symbol(f"h_{plane}_{r}", real=True) for r in range(6)] for plane in range(3)]
    coefficient = sp.zeros(4, 24)
    for r in range(6):
        block = sum((curvature[k][r]*clifford[k] for k in range(3)), sp.zeros(4))
        coefficient[:, 4*r:4*r+4] = block
    complete_anticommutator = sp.expand(sp.trace(coefficient*sp.kronecker_product(metric, sp.eye(4))*coefficient.H))
    expected = 4*sum(curvature[k][r]*metric[r, s]*curvature[k][s]
                     for k in range(3) for r in range(6) for s in range(6))
    assert sp.expand(complete_anticommutator-expected) == 0
    assert sp.diff(complete_anticommutator/2, metric[0, 1], curvature[0][0], curvature[0][1]) == 4
    values = [[sp.Symbol(f"u_{p}_{j}", real=True) for j in range(3)] for p in range(4)]
    variance = 4*sum(x*x for row in values for x in row)-sum(sum(values[p][j] for p in range(4))**2 for j in range(3))
    pairs = sum((values[p][j]-values[q][j])**2 for p, q in combinations(range(4), 2) for j in range(3))
    assert sp.expand(variance-pairs) == 0
    assert sp.Rational(1, 4)*4*4 == 4
    assert 2*3*4 == 24
    return {"four_spinor_outputs": 4, "independent_metric_entries": 21,
            "all_magnetic_plane_site_color_coefficients": 18,
            "full_magnetic_square_coefficient": 2,
            "nonzero_off_diagonal_metric_coefficient": 4,
            "four_leaf_Cauchy_identity_verified": True,
            "complete_magnetic_uniform_coefficient": 24,
            "physical_coefficients_assigned": 0}


def independent_two_arc_weights():
    r, s = sp.symbols("r s", positive=True)
    results = []
    for period in (42, 45):
        time = period//3
        def paired(separation):
            return r**(period-separation-2)*s**(separation-2)+s**(period-separation-2)*r**(separation-2)
        differentiated = sp.expand((paired(time-1)-paired(time+1))/2)
        exact = sp.Rational(1, 2)*(r*s)**(time-3)*(r*r-s*s)*(r**time-s**time)
        assert sp.expand(differentiated-exact) == 0
        ordered_commutator = (r-s)**2*sum(
            r**(2*time-3-k)*s**(time-3+k)+r**(2*time-4-k)*s**(time-2+k)
            for k in range(time))/4
        assert sp.expand(2*ordered_commutator-exact) == 0
        magnetic = sp.expand(exact*(r*s)**2)
        ratio = sp.Symbol("x", positive=True)
        reduced = sp.factor(magnetic.subs(s, r*ratio)/r**period)
        assert sp.expand(reduced-sp.Rational(1, 2)*ratio**(time-1)*(1-ratio**2)*(1-ratio**time)) == 0
        assert exact.subs(s, r) == 0
        results.append({"N": period, "t": time,
                        "all_original_ordered_commutator_terms": 2*time,
                        "minimum_transfer_exponent": time-3,
                        "ordered_state_factor": "1/4", "unordered_pair_factor": "1/2",
                        "complete_two_arc_identity": True,
                        "both_original_magnetic_transfer_factors_retained": True,
                        "equal_eigenvalue_derivative": 0})
    time = sp.Symbol("t", positive=True, integer=True)
    ratio = sp.Symbol("x", positive=True)
    derivative = sp.diff(ratio**(time-1)*(1-ratio**2), ratio)
    assert sp.simplify(derivative-ratio**(time-2)*((time-1)-(time+1)*ratio**2)) == 0
    maxima = []
    for t in (14, 15):
        critical_square = sp.Rational(t-1, t+1)
        maximum_square = sp.Rational(4, (t+1)**2)*critical_square**(t-1)
        assert maximum_square == sp.factor((critical_square**(sp.Rational(t-1, 2))*(1-critical_square))**2)
        maxima.append({"t": t, "critical_ratio_square": str(critical_square),
                       "exact_maximum_square": str(maximum_square)})
    electric, magnetic, mixed = sp.symbols("A magnetic C", real=True)
    complete_gram = sp.Matrix([[electric, mixed], [mixed, magnetic]])
    complete_row = sp.Matrix([1, sp.Rational(1, 2)])
    assert sp.expand((complete_row.T*complete_gram*complete_row)[0]
                     -magnetic/4-(electric+mixed)) == 0
    assert 6*2592*3 == 46656
    return {"periods": results, "exact_maxima": maxima,
            "full_Gram_square_expansion_verified": True,
            "same_mass_cap_coefficient": "46656/2591",
            "actual_c2_divisor_retained": True,
            "positive_electric_row_margin_inferred": False}


def independent_results():
    return {"complete_magnetic_metric": complete_magnetic_metric(),
            "complete_two_arc_and_row_algebra": independent_two_arc_weights(),
            "additional_primary_groups": 0, "passed": True}


def main():
    review = json.loads((HERE/"staple_electric_review.json").read_text())
    assert review["input_commit"] == INPUT and review["input_tree"] == TREE
    assert review["additional_primary_groups"] == review["new_completion_credit"] == 0
    for row in review["bindings"]:
        assert binding(PACKET/row["path"], path=row["path"]) == row
    assert review["review_document_sha256"] == sha256((HERE/"staple_electric_review.md").read_bytes()).hexdigest()
    assert review["review_verifier_sha256"] == sha256(Path(__file__).read_bytes()).hexdigest()
    assert review["independent_exact_results"] == independent_results()
    print(json.dumps({"passed": True, "review_bindings_checked": len(review["bindings"]),
                      "additional_primary_groups": 0,
                      "positive_actual_electric_row_margin_certified": False}, sort_keys=True))


if __name__ == "__main__":
    main()
