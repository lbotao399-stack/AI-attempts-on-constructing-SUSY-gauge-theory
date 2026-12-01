#!/usr/bin/env python3
"""Exact full-current recurrence and discrete determinant reference.

Two primary groups: independent scalar algebra, then complete rational
four-spinor trace fixtures. Auxiliary spectra are not physical eigenvalues
and no Haar integral or signed physical insertion is evaluated. The
physical insertion is defined by the full-link source proof, never by
assigning the auxiliary per-transition array below to the physical law.
"""

import argparse
import json
from pathlib import Path

import sympy as sp


def zero(value):
    assert sp.cancel(sp.expand(value)) == 0


def real_pair(left, right):
    return sp.expand(sp.re((left.conjugate().T * right)[0]))


def symbolic_group():
    c1, c2, c1p, c1m, c2p, c2m, m, i1, i2 = sp.symbols(
        "c1 c2 c1p c1m c2p c2m m i1 i2", real=True
    )
    d1 = (c1p - c1m) / 2
    d2 = (c2p - c2m) / 2
    a1 = (c1p + c1m) / 2
    a2 = (c2p + c2m) / 2
    wronskian = c1 * d1 - c2 * d2
    tau1 = ((1 + m) * c1 - a1 + d2 + i1) / 2
    tau2 = ((1 + m) * c2 - a2 + d1 + i2) / 2
    numerator = d1 * tau1 - d2 * tau2
    determinant = c1 * tau2 - c2 * tau1
    product_difference = (c2p**2 - c1p**2 - c2m**2 + c1m**2) / 2
    numerator_reference = (1 + m) * wronskian / 2 + product_difference / 4
    determinant_reference = (
        (c2 - c1) * (c2m + c1m) - (c2 + c1) * (c2p - c1p)
    ) / 4
    opposite_reference = (
        (c2 + c1) * (c2m - c1m) - (c2 - c1) * (c2p + c1p)
    ) / 4
    zero(numerator - numerator_reference - (d1 * i1 - d2 * i2) / 2)
    zero(determinant - determinant_reference - (c1 * i2 - c2 * i1) / 2)
    zero(determinant_reference + opposite_reference - wronskian)
    zero(-d2 * determinant - c1 * numerator + wronskian * tau1)
    zero(-d1 * a1 - (-d2) * a2 - product_difference / 2)
    zero(sp.diff(determinant_reference, m))

    ratio = sp.symbols("ratio", positive=True)
    slope = (ratio - 1 / ratio) / 2
    twice_slope = (ratio**2 - 1 / ratio**2) / 2
    numerator_limit = ratio / 2 - twice_slope / (4 * slope)
    zero(numerator_limit - slope / 2)
    zero((ratio - 1 / ratio) / (4 * slope) - sp.Rational(1, 2))
    positive_ratio = sp.Rational(2593, 2592)
    assert numerator_limit.subs(ratio, positive_ratio) == sp.Rational(5185, 26884224)
    assert slope.subs(ratio, positive_ratio) == sp.Rational(5185, 13442112)
    return {
        "finite_time_readout_algebra": True,
        "centered_difference_of_complete_current_product": True,
        "explicit_bare_mass_cancels_from_determinant_reference": True,
        "both_references_sum_exactly_to_W": True,
        "shared_source_same_mass_elimination": True,
        "positive_endpoint_numerator_reference_over_W": "5185/26884224",
        "positive_endpoint_determinant_reference_over_W": "1/2",
    }


def trace_group():
    I = sp.I
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    reverse_spin = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                              [0, 0, 0, -1], [0, 0, 1, 0]])
    assert gamma0.H == gamma0
    assert gamma0 * gamma0 == sp.eye(4)
    assert reverse_spin.H * reverse_spin == sp.eye(4)
    assert reverse_spin * gamma0 == -gamma0 * reverse_spin
    seeds = [
        (0, sp.Rational(9, 16), sp.Rational(1, 4),
         sp.Matrix([1 + I, 2 - I, -1 + 2 * I, 3]),
         sp.Matrix([2 - I, -1, 1 + I, 2 * I])),
        (1, sp.Rational(16, 25), sp.Rational(1, 25),
         sp.Matrix([2, 1 + I, -3 + I, 1 - 2 * I]),
         sp.Matrix([-1 + I, 2, I, -2 - I])),
        (-1, sp.Rational(25, 36), sp.Rational(4, 9),
         sp.Matrix([1 - I, -2 + I, 1 + 3 * I, 2]),
         sp.Matrix([2, -I, -1 + I, 3 - I])),
        (2, sp.Rational(9, 25), sp.Rational(1, 25),
         sp.zeros(4, 1), sp.Matrix([1 + I, 2 - I, 3, -2 * I])),
        (0, sp.Rational(4, 25), sp.Rational(4, 25),
         sp.Matrix([1, 2 * I, -1 + I, 2 - I]),
         sp.Matrix([I, 1 - I, 2, -1 + I])),
    ]
    ordered = []
    for momentum, left, right, current, electric in seeds:
        ordered.append((momentum, left, right, current, electric))
        ordered.append((momentum, right, left,
                        reverse_spin * current.conjugate(),
                        reverse_spin * electric.conjugate()))
    output = []
    for N in (36, 39, 42, 45):
        t = N // 3
        partition = sp.Rational(17, 11)
        divisor = N**3 * partition

        def currents(time, rows=ordered):
            first = second = sp.Integer(0)
            for momentum, left, right, current, electric in rows:
                weight = left**(N - time - 2) * right**(time - 2) / divisor
                first -= weight * real_pair(current, gamma0 * current)
                second += weight * real_pair(current, current)
            return first, second

        c1, c2 = currents(t)
        c1p, c2p = currents(t + 1)
        c1m, c2m = currents(t - 1)
        d1 = (c1p - c1m) / 2
        d2 = (c2p - c2m) / 2
        wronskian = c1 * d1 - c2 * d2
        det_reference = ((c2 - c1) * (c2m + c1m)
                         - (c2 + c1) * (c2p - c1p)) / 4
        opposite_reference = ((c2 + c1) * (c2m - c1m)
                              - (c2 - c1) * (c2p + c1p)) / 4
        assert 0 < det_reference < wronskian
        assert opposite_reference > 0
        zero(det_reference + opposite_reference - wronskian)
        for time in (t - 1, t, t + 1):
            reflected_first, reflected_second = currents(N - time)
            first, second = currents(time)
            zero(reflected_first + first)
            zero(reflected_second - second)

        double_sum = sp.Integer(0)
        positive_pairs = 0
        for row1 in ordered:
            _, r1, s1, u1, _ = row1
            a1 = r1**(N - t - 1) * s1**(t - 3) / divisor
            a1 *= real_pair(u1, u1) - real_pair(u1, gamma0 * u1)
            x1 = s1 / r1
            assert a1 >= 0
            for row2 in ordered:
                _, r2, s2, u2, _ = row2
                a2 = r2**(N - t - 1) * s2**(t - 3) / divisor
                a2 *= real_pair(u2, u2) - real_pair(u2, gamma0 * u2)
                x2 = s2 / r2
                term = a1 * a2 * (x1 - x2) * (x1**t - x2**t) / 8
                assert term >= 0
                positive_pairs += int(bool(term > 0))
                double_sum += term
        zero(det_reference - double_sum)
        assert positive_pairs > 0

        # The reverse orientations cannot be dropped from the actual
        # reflected-current formula. A forward-only truncation violates
        # the reflection identity used in the kernel derivation.
        bad1, bad2 = currents(t, seeds)
        bad1r, bad2r = currents(N - t, seeds)
        assert bad1r != -bad1 or bad2r != bad2
        zero_current_insertion_norm = sp.Integer(0)
        equal_current = sp.Integer(0)
        signed_cases = []
        for mass in (-sp.Rational(1, 2592), sp.Integer(0), sp.Rational(1, 2592)):
            tau1 = tau2 = insertion1 = insertion2 = sp.Integer(0)
            omitted_equal_insertion2 = sp.Integer(0)
            for momentum, left, right, current, electric in ordered:
                weight = left**(N - t - 2) * right**(t - 2) / divisor
                shift_ratio = right / left
                difference = (shift_ratio - 1 / shift_ratio) / 2
                average = (shift_ratio + 1 / shift_ratio) / 2
                # This auxiliary full vector uses the original coherent
                # gamma-zero convention of the readouts, not a claimed
                # spectral representation for the new physical source.
                insertion = (-difference * gamma0 * (2 * electric - current)
                             - (1 + mass - average) * current)
                tau1 += weight * difference * real_pair(current, electric)
                tau2 -= weight * difference * real_pair(current, gamma0 * electric)
                insertion1 -= weight * real_pair(current, gamma0 * insertion)
                insertion2 += weight * real_pair(current, insertion)
                if left != right:
                    omitted_equal_insertion2 += weight * real_pair(current, insertion)
                else:
                    assert insertion == -mass * current
                    if mass == 0:
                        equal_current += weight * real_pair(current, current)
                if current == sp.zeros(4, 1) and mass == 0:
                    zero_current_insertion_norm += weight * real_pair(insertion, insertion)
            zero(2 * tau1 - ((1 + mass) * c1 - (c1p + c1m) / 2 + d2 + insertion1))
            zero(2 * tau2 - ((1 + mass) * c2 - (c2p + c2m) / 2 + d1 + insertion2))
            numerator = d1 * tau1 - d2 * tau2
            determinant = c1 * tau2 - c2 * tau1
            numerator_reference = ((1 + mass) * wronskian / 2
                                   + (c2p**2 - c1p**2 - c2m**2 + c1m**2) / 8)
            zero(numerator - numerator_reference - (d1 * insertion1 - d2 * insertion2) / 2)
            zero(determinant - det_reference - (c1 * insertion2 - c2 * insertion1) / 2)
            zero(-d2 * determinant - c1 * numerator + wronskian * tau1)
            if mass:
                assert insertion2 != omitted_equal_insertion2
            assert numerator != 0
            assert determinant != 0
            # Changing the entire electric mark to its negative changes
            # both original signed readouts. A reference sign therefore
            # cannot establish the actual sign without its insertion.
            assert (-d1 * tau1 + d2 * tau2) == -numerator
            signed_cases.append({"mass": str(mass),
                                 "fixture_numerator_sign": int(sp.sign(numerator)),
                                 "fixture_determinant_sign": int(sp.sign(determinant)),
                                 "equal_gap_insertion_retained": True})
        assert zero_current_insertion_norm > 0
        assert equal_current > 0
        output.append({
            "N": N,
            "t": t,
            "complete_ordered_rows": len(ordered),
            "distinct_common_momenta": len(set(row[0] for row in ordered)),
            "strictly_positive_independent_history_kernel_terms": positive_pairs,
            "both_arcs_and_ordered_zero_gap_current": True,
            "nonzero_insertion_at_zero_current_retained": True,
            "reverse_arc_deletion_detected": True,
            "equal_gap_insertion_deletion_detected": True,
            "signed_cases": signed_cases,
        })
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = {
        "primary_exact_groups": 2,
        "scalar_recurrence_group": symbolic_group(),
        "complete_spinor_trace_group": trace_group(),
        "physical_Haar_integral_evaluated": False,
        "physical_signed_insertion_bound_established": False,
        "physical_endpoint_supplier_established": False,
        "new_completion_credit": 0,
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        Path(__file__).with_name("current_recurrence_and_determinant_receipt.json").write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
