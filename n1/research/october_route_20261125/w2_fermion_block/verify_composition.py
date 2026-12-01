#!/usr/bin/env python3
"""Exact finite controls for composition_and_normalization.md.

The complete 12-generator calculation retains four intermediate, four
original, and four final Majorana coordinates.  It checks identities of
kernel polynomials, hence all coefficients before any original density or
source polynomial is contracted.  The matrix fixture is a complete centered
81-site raw block.  No repeated interacting physical RG estimate is claimed.
"""

import argparse
from fractions import Fraction as F
import hashlib
import importlib.util
from itertools import combinations, permutations, product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ENGINE_PATH = HERE / "body_soul" / "verify_reality_sources.py"
if not ENGINE_PATH.is_file():
    # The same reviewed engine can be a sibling in the integrated packet.
    ENGINE_PATH = HERE / "verify_reality_sources.py"
spec = importlib.util.spec_from_file_location("majorana_exact_engine", ENGINE_PATH)
assert spec is not None and spec.loader is not None
engine = importlib.util.module_from_spec(spec)
spec.loader.exec_module(engine)


def kernel(output, original, q, physical):
    coefficient = 3 if physical else 1
    dilation = engine.SQRT3 if physical else engine.ONE
    center = [engine.padd(x, engine.pscale(-engine.E(q)/dilation, y))
              for x, y in zip(output, original)]
    exponent = engine.pscale(F(-coefficient, 2),
                             engine.quadratic(center, C, center))
    return engine.pscale(F(1, coefficient**2), engine.pexp(exponent, 12))


def expected_composition(final, original, q1, q2, contact, physical):
    mean = q1*q2/(3 if physical else 1)
    center = [engine.padd(x, engine.pscale(-mean, y))
              for x, y in zip(final, original)]
    exponent = engine.pscale(-F(1, 2)/contact,
                             engine.quadratic(center, C, center))
    return engine.pscale(contact**2, engine.pexp(exponent, 12))


def integrate_even_block(polynomial, offset):
    # Four integrated coordinates have even degree; moving the full block
    # past any preceding external coordinates gives no extra sign.
    mask_top = 15 << offset
    return engine.pscale(engine.ONE/engine.pfaffian(C), {
        mask ^ mask_top: value for mask, value in polynomial.items()
        if mask & mask_top == mask_top})


def check_all_external_coefficients(actual, expected):
    # Initial lambda occupies bits 4..7 and final zeta bits 8..11.
    assert all(mask & 15 == 0 and mask < 1 << 12 for mask in actual)
    assert all(mask & 15 == 0 and mask < 1 << 12 for mask in expected)
    for external_mask in range(1 << 8):
        mask = external_mask << 4
        assert actual.get(mask, engine.ZERO) == expected.get(mask, engine.ZERO)
    assert actual == expected


def check_convolutions():
    intermediate = [engine.var(i) for i in range(4)]
    original = [engine.var(i+4) for i in range(4)]
    final = [engine.var(i+8) for i in range(4)]
    cases = [(F(1), F(1)), (F(1), F(1, 3)), (F(1, 3), F(1)),
             (F(1, 3), F(1, 3)), (F(1, 9), F(1, 9)),
             (F(2, 3), F(1, 9)), (F(-1, 3), F(1, 3))]
    records = []
    for q1, q2 in cases:
        physical_result = None
        for physical in (True, False):
            first = kernel(intermediate, original, q1, physical)
            second = kernel(final, intermediate, q2, physical)
            actual = engine.integrate_first_four(engine.pmul(second, first), C)
            contact = F(1, 3)+q2*q2/9 if physical else 1+q2*q2
            expected = expected_composition(final, original, q1, q2,
                                            contact, physical)
            check_all_external_coefficients(actual, expected)
            assert integrate_even_block(actual, 8) == {0: engine.ONE}
            assert actual.get(0, engine.ZERO).rational_real() == contact**2
            assert engine.J(actual) == actual
            # The highest final coefficient certifies normalized saturation.
            assert actual.get(15 << 8, engine.ZERO) == engine.pfaffian(C)
            record = {
                "q1": str(q1), "q2": str(q2),
                "kernel": "canonical physical" if physical else "N15 unrescaled b=1",
                "contact": str(contact),
                "mean_coefficient": str(q1*q2/(3 if physical else 1)),
                "normalizing_scalar": str(contact**2),
                "generator_count_before_integration": 12,
                "all_initial_final_coefficient_slots_checked": 256,
                "nonzero_output_coefficients": len(actual),
                "complete_coefficient_identity": True,
                "normalized_final_integration": True,
                "saturated_final_coefficient_retained": True,
                "joint_quaternionic_reality": True,
            }
            if physical:
                physical_result = actual
                if q2*q2 != 1:
                    wrong = expected_composition(final, original, q1, q2,
                                                 F(4, 9), True)
                    assert actual != wrong
                    actual_constant = actual.get(0, engine.ZERO).rational_real()
                    wrong_constant = wrong.get(0, engine.ZERO).rational_real()
                    assert actual_constant != wrong_constant
                    record["wrong_coisometric_contact_rejected"] = {
                        "wrong_contact": "4/9",
                        "actual_constant_coefficient": str(actual_constant),
                        "wrong_constant_coefficient": str(wrong_constant),
                    }
                else:
                    assert contact == F(4, 9)
                if q1*q1 != q2*q2:
                    wrong_order_contact = F(1, 3)+q1*q1/9
                    assert actual != expected_composition(
                        final, original, q1, q2, wrong_order_contact, True)
                    record["contact_depends_on_second_block_not_first"] = True
            else:
                assert actual != physical_result
                physical_contact = F(1, 3)+q2*q2/9
                assert contact != physical_contact
                record["different_from_physical_convolution"] = True
                record["physical_contact_for_comparison"] = str(physical_contact)
            records.append(record)
    return records


def identity3():
    return tuple(tuple(F(i == j) for j in range(3)) for i in range(3))


def transpose3(a):
    return tuple(zip(*a))


def multiply3(a, b):
    return tuple(tuple(sum((a[i][k]*b[k][j] for k in range(3)), F(0))
                       for j in range(3)) for i in range(3))


def add3(a, b):
    return tuple(tuple(a[i][j]+b[i][j] for j in range(3)) for i in range(3))


def scale3(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def determinant(a):
    if not a:
        return F(1)
    return sum(((-1)**j*a[0][j]*determinant(
        tuple(tuple(row[k] for k in range(len(a)) if k != j)
              for row in a[1:])) for j in range(len(a))), F(0))


def all_principal_minors(a):
    return [determinant(tuple(tuple(a[i][j] for j in indices) for i in indices))
            for count in (1, 2, 3) for indices in combinations(range(3), count)]


def encoded_matrix(a):
    return [[str(value) for value in row] for row in a]


def check_raw_contact_fixture():
    identity = identity3()
    zero = scale3(F(0), identity)
    rotations = []
    for axis in range(3):
        a = [list(row) for row in identity]
        i, j = (axis+1) % 3, (axis+2) % 3
        a[i][i], a[j][j], a[i][j], a[j][i] = F(0), F(0), F(-1), F(1)
        a = tuple(tuple(row) for row in a)
        assert multiply3(a, transpose3(a)) == identity
        assert determinant(a) == 1
        rotations.append(a)

    def shift(x, axis, sign):
        y = list(x)
        y[axis] += sign
        return tuple(y)

    def adjoint_link(x, axis):
        code = sum((i+1)*(x[i]+1) for i in range(4))+2*axis
        return identity if code % 5 == 0 else rotations[code % 3]

    def signed_link(x, axis):
        a = adjoint_link(x, axis)
        # On representatives (-1,0,1), the thermal seam is the -1 -> 0 edge.
        return scale3(F(-1), a) if axis == 0 and x[0] == -1 else a

    raw_columns = []
    path_count = 0
    for endpoint in product((-1, 0, 1), repeat=4):
        active = tuple(mu for mu in range(4) if endpoint[mu])
        orders = list(permutations(active))
        mean = zero
        for order in orders:
            x, transport = (0, 0, 0, 0), identity
            for axis in order:
                sign = endpoint[axis]
                if sign == 1:
                    link = signed_link(x, axis)
                else:
                    link = transpose3(signed_link(shift(x, axis, -1), axis))
                transport = multiply3(transport, link)
                x = shift(x, axis, sign)
            assert x == endpoint
            mean = add3(mean, scale3(F(1, len(orders)), transport))
            path_count += 1
        raw_columns.append(scale3(F(1, 9), mean))
        if endpoint == (0, 0, 0, 0):
            assert raw_columns[-1] == scale3(F(1, 9), identity)
    assert len(raw_columns) == 81 and path_count == 633
    gram = zero
    for q in raw_columns:
        gram = add3(gram, multiply3(q, transpose3(q)))
    lower_minors = all_principal_minors(add3(gram, scale3(F(-1, 81), identity)))
    upper_minors = all_principal_minors(add3(identity, scale3(-1, gram)))
    assert len(lower_minors) == len(upper_minors) == 7
    assert all(x >= 0 for x in lower_minors+upper_minors)
    assert gram != identity
    assert gram != scale3(gram[0][0], identity)

    # A finite algebraic sequence: place the same preceding color contact
    # in every one of the 81 child slots before the next raw block map.
    # No common original gauge-field realization across all eight levels
    # is asserted; this checks the matrix recurrence and its norm bounds.
    contact = zero
    scalar_coisometric = F(0)
    scalar_unrescaled = F(0)
    steps = []
    for j in range(1, 9):
        pushed = zero
        for q in raw_columns:
            pushed = add3(pushed, multiply3(multiply3(q, contact), transpose3(q)))
        contact = scale3(F(1, 3), add3(identity, pushed))
        lower = F(81, 242)*(1-F(1, 243)**j)
        upper = (1-F(1, 3)**j)/2
        assert lower == sum((F(1, 3)*F(1, 243)**r for r in range(j)), F(0))
        assert upper == sum((F(1, 3)**(r+1) for r in range(j)), F(0))
        below = all_principal_minors(add3(contact, scale3(-lower, identity)))
        above = all_principal_minors(add3(scale3(upper, identity), scale3(-1, contact)))
        assert all(x >= 0 for x in below+above)
        assert all(x >= 0 for x in all_principal_minors(
            add3(contact, scale3(F(-1, 3), identity))))
        assert all(x >= 0 for x in all_principal_minors(
            add3(scale3(F(1, 2), identity), scale3(-1, contact))))
        if j == 1:
            assert contact == scale3(F(1, 3), identity)
        if j == 2:
            assert contact == add3(scale3(F(1, 3), identity), scale3(F(1, 9), gram))
            assert contact != scale3(F(4, 9), identity)
        scalar_coisometric = F(1, 3)+scalar_coisometric/3
        scalar_unrescaled += 1
        assert scalar_coisometric == upper
        assert scalar_unrescaled == j
        determinant_contact = determinant(contact)
        assert F(1, 3)**6 <= determinant_contact**2 <= F(1, 2)**6
        steps.append({
            "substeps": j,
            "raw_color_contact": encoded_matrix(contact),
            "sharp_lower_bound": str(lower), "sharp_upper_bound": str(upper),
            "all_seven_lower_principal_minors": [str(x) for x in below],
            "all_seven_upper_principal_minors": [str(x) for x in above],
            "normalizing_scalar_for_one_full_spin_color_cell": str(determinant_contact**2),
            "coisometric_physical_contact": str(scalar_coisometric),
            "coisometric_unrescaled_b1_contact": str(scalar_unrescaled),
        })
    return {
        "fixture": "Centered 3^4 cell; noncommuting integer SO(3) adjoint links; prescribed thermal seam",
        "fine_sites": 81, "fine_spin_color_coordinates": 972,
        "all_shortest_paths": path_count, "raw_Q_center_column": "I/9",
        "raw_color_Gram": encoded_matrix(gram),
        "raw_Gram_is_not_scalar": True, "raw_Gram_is_not_identity": True,
        "Gram_minus_I_over_81_all_principal_minors": [str(x) for x in lower_minors],
        "I_minus_Gram_all_principal_minors": [str(x) for x in upper_minors],
        "contact_recurrence_steps": steps,
        "recurrence_scope": "Exact block-diagonal algebraic inputs, not a proof of one common gauge realization or an interacting calendar",
    }


C, _, _, _ = engine.spin_matrices()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    convolutions = check_convolutions()
    fixture = check_raw_contact_fixture()
    proof = HERE / "composition_and_normalization.md"
    result = {
        "schema": 1, "status": "PASS", "task": "W2 October route, Issue116",
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, body_soul agent",
        "arithmetic": "Exact Q(i,sqrt(3)) Grassmann coefficients and Fraction matrix entries",
        "canonical_input": "82be13a88f2fc0b8f30fa39f2201da0fc538b63f",
        "recovery_input": "17afe8b9a789252b287ff4faab11af546ad16052",
        "polar_input": "0d6283ea26755b4393ee75194c68b03fc33a6427",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "engine_sha256": hashlib.sha256(ENGINE_PATH.read_bytes()).hexdigest(),
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "complete_convolutions": convolutions,
        "raw_contact_matrix": fixture,
        "excluded_claims": ["arbitrary-volume verification by finite testing",
                            "actual next-input closure", "complete interacting RG trajectory",
                            "critical-mass tuning", "new milestone score", "Lean verification"],
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({
        "status": "PASS", "complete_12_generator_convolutions": len(convolutions),
        "external_coefficient_slots_per_case": 256,
        "raw_block_paths": fixture["all_shortest_paths"],
        "matrix_contact_steps": len(fixture["contact_recurrence_steps"]),
        "wrong_coisometric_contact_rejected": sum(
            "wrong_coisometric_contact_rejected" in record for record in convolutions),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
