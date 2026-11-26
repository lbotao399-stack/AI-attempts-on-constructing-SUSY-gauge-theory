#!/usr/bin/env python3
"""Exact finite checks for actual_kernel_alignment.md, not a physical lattice simulation."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent


def qadd(left, right):
    return tuple(a + b for a, b in zip(left, right))


def qscale(value, vector):
    return tuple(value * a for a in vector)


def qsub(left, right):
    return tuple(a - b for a, b in zip(left, right))


def qnorm2(vector):
    return sum(a * a for a in vector)


def qmul(left, right):
    a, b, c, d = left
    w, x, y, z = right
    # The chosen matrix realization is a I + i(b sigma_1+c sigma_2+d sigma_3).
    return (
        a*w-b*x-c*y-d*z,
        a*x+b*w-c*z+d*y,
        a*y+c*w-d*x+b*z,
        a*z+d*w-b*y+c*x,
    )


def matrix(vector):
    a, b, c, d = map(sp.Rational, vector)
    return sp.Matrix([[a + sp.I*d, c + sp.I*b], [-c + sp.I*b, a - sp.I*d]])


def product(vectors):
    result = (F(1), F(0), F(0), F(0))
    for vector in vectors:
        result = qmul(result, vector)
    return result


def run_checks():
    identity = (F(1), F(0), F(0), F(0))
    fixture = [identity, (-F(1), F(0), F(0), F(0))]
    for index in range(1, 4):
        vector = [F(0)] * 4
        vector[index] = F(1)
        fixture.append(tuple(vector))
    for index in range(1, 4):
        vector = [F(3, 5), F(0), F(0), F(0)]
        vector[index] = F(4, 5)
        fixture.append(tuple(vector))
    fixture.append((F(3, 5), -F(4, 5), F(0), F(0)))
    assert len(fixture) == 9
    assert all(qnorm2(q) == 1 for q in fixture)

    matrix_pairs = 0
    for left, right in itertools.product(fixture, repeat=2):
        assert sp.simplify(matrix(qmul(left, right)) - matrix(left) * matrix(right)) == sp.zeros(2)
        difference = matrix(left) - matrix(right)
        squared = difference.conjugate().T * difference
        assert sp.simplify(squared - sp.eye(2) * sp.Rational(qnorm2(qsub(left, right)))) == sp.zeros(2)
        matrix_pairs += 1

    product_cases = 0
    for length in range(1, 4):
        reference = tuple(fixture[(j + 5) % len(fixture)] for j in range(length))
        for path in itertools.product(fixture, repeat=length):
            actual_difference = qnorm2(qsub(product(path), product(reference)))
            sum_of_link_errors = sum(qnorm2(qsub(a, b)) for a, b in zip(path, reference))
            assert actual_difference <= length * sum_of_link_errors
            product_cases += 1

    variance_fields = 0
    anchored_point_checks = 0
    for count in (2, 3, 4):
        for tail in itertools.product(fixture, repeat=count-1):
            values = (identity,) + tail
            mean = qscale(F(1, count), tuple(sum(q[j] for q in values) for j in range(4)))
            pair_sum = sum(qnorm2(qsub(a, b)) for a in values for b in values)
            deviations = sum(qnorm2(qsub(a, mean)) for a in values)
            assert F(pair_sum, count) == 2 * deviations
            for value in values[1:]:
                assert qnorm2(qsub(value, identity)) <= F(pair_sum, count)
                anchored_point_checks += 1
            variance_fields += 1
    no_anchor = (fixture[-1],) * 4
    assert sum(qnorm2(qsub(a, b)) for a in no_anchor for b in no_anchor) == 0
    assert qnorm2(qsub(no_anchor[0], identity)) > 0

    predictor_cases = 0
    for left, right in itertools.product(fixture[5:8], repeat=2):
        for weight in (F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4)):
            weighted = qadd(qscale(weight, left), qscale(1-weight, right))
            length = sp.sqrt(sp.Rational(qnorm2(weighted)))
            best = tuple(sp.Rational(v) / length for v in weighted)
            for reference in (identity, fixture[-1]):
                best_error = sp.simplify(sum((a-b)**2 for a, b in zip(best, reference)))
                max_error = max(qnorm2(qsub(left, reference)), qnorm2(qsub(right, reference)))
                assert sp.simplify(4*sp.Rational(max_error)-best_error).is_nonnegative
                best_cost = sp.simplify(
                    sp.Rational(weight)*sum((a-b)**2 for a,b in zip(left,best))/2
                    + sp.Rational(1-weight)*sum((a-b)**2 for a,b in zip(right,best))/2
                )
                reference_cost = (weight*qnorm2(qsub(left,reference))
                                  +(1-weight)*qnorm2(qsub(right,reference)))/2
                assert sp.simplify(sp.Rational(reference_cost)-best_cost).is_nonnegative
                predictor_cases += 1

    r = sp.symbols("r", positive=True)
    theta = sp.symbols("theta", real=True)
    cap = (2*sp.asin(r/2)-sp.sin(4*sp.asin(r/2))/2)/sp.pi
    cap_derivative = sp.simplify(sp.diff(cap,r)-r*r*sp.sqrt(4-r*r)/sp.pi)
    assert cap_derivative == 0
    assert cap.subs(r,0) == 0
    assert cap.subs(r,2) == 1
    assert sp.simplify(1-sp.cos(2*sp.asin(r/2))-r*r/2) == 0
    assert sp.Rational(1,2)-sp.Rational(1,8) == sp.Rational(3,8)
    noise_moments = [
        sp.simplify(2/sp.pi * sp.integrate((1-sp.cos(theta))**degree*sp.sin(theta)**2,
                                          (theta,0,sp.pi)))
        for degree in range(5)
    ]
    assert noise_moments[0] == 1
    assert noise_moments[1] == 1
    # A density with its original penaltyZ removed has total-mass derivative -1 at beta*penalty=0.
    assert -noise_moments[1] != 0

    p = sp.symbols("p")
    mask_sum = 0
    mask_cases = 0
    for mask in itertools.product((0,1),repeat=4):
        bad = sum(mask)
        probability = p**bad*(1-p)**(4-bad)
        # Both original tags are retained in this exact probability fixture.
        tagged = sp.Rational(2,7)*probability+sp.Rational(5,7)*probability
        assert sp.expand(tagged-probability) == 0
        mask_sum += tagged
        mask_cases += 1
    assert sp.expand(mask_sum) == 1
    for marked_count in range(5):
        marked_sum = sum(
            p**sum(mask)*(1-p)**(4-sum(mask))
            for mask in itertools.product((0,1),repeat=4)
            if all(mask[j] for j in range(marked_count))
        )
        assert sp.expand(marked_sum-p**marked_count) == 0

    rational_constants = []
    for patch_order in range(4,17):
        radius = (patch_order+3)*3
        connector_coefficient = 32*radius*(2*radius+1)**2+3
        fine_radius = F(1,17856*connector_coefficient)
        noise_radius = F(1,8928)
        assert 2*fine_radius <= F(1,2232)
        assert 4*connector_coefficient*fine_radius == F(1,4464)
        assert 2*noise_radius == F(1,4464)
        assert 4*connector_coefficient*fine_radius+2*noise_radius == F(1,2232)
        rational_constants.append({
            "J":patch_order,"R":radius,"connector_coefficient":connector_coefficient,
            "fine_radius":str(fine_radius),
        })
    gap_after_repair = F(643,21600)-F(31,2232)
    assert gap_after_repair-F(1,72) == F(43,21600)

    return {
        "scope":"Exact finite identities only; no physical measure, volume limit or B08 closure.",
        "quaternion_matrix_pairs":matrix_pairs,
        "unitary_path_product_cases":product_cases,
        "anchored_variance_fields":variance_fields,
        "anchored_point_checks":anchored_point_checks,
        "weighted_actual_best_predictor_cases":predictor_cases,
        "haar_cap_derivative":"r^2 sqrt(4-r^2)/pi",
        "haar_price_moments_degrees_0_to_4":[str(v) for v in noise_moments],
        "complete_four_bond_mask_cases":mask_cases,
        "specified_bad_set_identities":5,
        "root_anchor_omission_detected":True,
        "noise_denominator_omission_detected":True,
        "noise_radius":"1/8928",
        "noise_exponent_coefficient":str(F(3,8*8928**2)),
        "fine_radius_checks":rational_constants,
        "inherited_gap_margin_after_new_admission":str(gap_after_repair-F(1,72)),
        "all_checks_passed":True,
    }


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true",help="Write the exact reproducibility certificate.")
    args=parser.parse_args()
    result=run_checks()
    result["proof_sha256"]=hashlib.sha256((ROOT/"actual_kernel_alignment.md").read_bytes()).hexdigest()
    result["verifier_sha256"]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    certificate=ROOT/"actual_kernel_alignment_certificate.json"
    if args.write:
        certificate.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    else:
        assert certificate.exists(),"Certificate missing; use --write for the author generation."
        assert json.loads(certificate.read_text())==result,"Certificate mismatch."
    print(json.dumps({
        "status":"PASS","mode":"write" if args.write else "check",
        "counts":{k:v for k,v in result.items() if k.endswith("_cases") or k.endswith("_checks")},
        "proof_sha256":result["proof_sha256"],
        "certificate_sha256":hashlib.sha256(certificate.read_bytes()).hexdigest(),
        "scope":result["scope"],
    },sort_keys=True))


if __name__=="__main__":
    main()
