#!/usr/bin/env python3
"""Exact midpoint kernels and original full-spinor thermal contractions.

These finite spectra are algebra fixtures. No physical Haar integral,
Pfaffian, transfer spectrum, signed endpoint, or mass sequence is computed.
The analytic manuscript, not a finite sample, proves the uniform estimates.
"""
import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


def zero(value):
    assert sp.cancel(sp.expand(value)) == 0


def real_pair(left, right):
    return sp.expand(sp.re((left.conjugate().T * right)[0]))


def exact_scalar_kernels():
    q, y = sp.symbols("q y", positive=True)
    sh = (y-y**-1)/2
    ch = (y+y**-1)/2
    zero(sh*((ch/sh)**2-1)-1/sh)
    zero(sh*(ch/sh-1)-1/y)
    zero(((ch/sh)**2-1)-2*(ch/sh-1)-(ch/sh-1)**2)
    records = []
    for N in (36, 39, 42, 45):
        t = N//3
        half_t = sp.Rational(t, 2)
        sh_gap = (q-q**-1)/2
        sh_time = (q**half_t-q**-half_t)/2
        if N % 2 == 0:
            midpoint_cosh = sp.Integer(1)
            ratio = sh_gap*q**-half_t
            derivative = q**(-half_t-2)*((2-t)*q**2+t+2)/4
            maximizing_q = sp.sqrt(sp.Rational(t+2, t-2))
            maximum_squared = (
                sp.Rational(4, (t+2)**2)
                * sp.Rational(t-2, t+2)**sp.Rational(t-2, 2)
            )
        else:
            midpoint_cosh = (sp.sqrt(q)+1/sp.sqrt(q))/2
            ratio = q**(-sp.Rational(t-1, 2))-q**(-sp.Rational(t+1, 2))
            zero(ratio-sh_gap*q**-half_t/midpoint_cosh)
            derivative = q**(-sp.Rational(t+3, 2))*((t+1)-(t-1)*q)/2
            maximizing_q = sp.Rational(t+1, t-1)
            maximum_squared = (
                sp.Rational(2, t+1)
                * sp.Rational(t-1, t+1)**sp.Rational(t-1, 2)
            )**2
        zero(sp.diff(ratio, q)-derivative)
        zero(derivative.subs(q, maximizing_q))
        zero(ratio.subs(q, maximizing_q)**2-maximum_squared)
        assert 0 < maximum_squared < sp.Rational(1, t**2)
        assert sp.limit(ratio, q, 1, dir="+") == 0
        assert sp.limit(ratio, q, sp.oo) == 0
        second_ratio = sh_gap/(sh_time*midpoint_cosh)
        assert sp.limit(second_ratio, q, 1, dir="+") == sp.Rational(2, t)
        records.append({
            "N": N, "t": t,
            "first_moment_sharp_constant_squared": str(maximum_squared),
            "first_moment_stationary_point_and_both_boundary_limits": True,
            "second_moment_sharp_small_gap_limit": str(sp.Rational(2, t)),
        })
    return {
        "hyperbolic_first_and_second_moment_identities": True,
        "first_moment_remainder_vs_second_moment_identity": True,
        "parity_checks": records,
        "uniform_inequalities_supplied_by_analytic_proof": True,
    }


def complete_four_spinor_contractions():
    I = sp.I
    gamma0 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    assert gamma0 == gamma0.conjugate().T
    assert gamma0*gamma0 == sp.eye(4)
    # All four complex outputs remain in every whole-source contraction.
    source_rows = [
        (0, sp.Rational(7, 5), sp.Rational(1),
         sp.Matrix([1, I, 2, -1]), sp.Matrix([I, 2, -1, 1+I])),
        (1, sp.Rational(5, 4), sp.Rational(3, 4),
         sp.Matrix([1+I, 2, 3*I, 1]), sp.Matrix([2, 1-I, I, -2])),
        (-1, sp.Rational(9, 8), sp.Rational(1),
         sp.Matrix([2, -I, 1+I, 3]), sp.Matrix([1, 2*I, -3, 1])),
        (0, sp.Rational(4, 3), sp.Rational(5, 6),
         sp.zeros(4, 1), sp.Matrix([3, I, -2, 1+I])),
        (-1, sp.Rational(101, 100), sp.Rational(1),
         sp.Matrix([1, 1+I, -I, 2]), sp.Matrix([2-I, 1, I, -1])),
    ]
    # These are ordered ordinary zero-gap entries. They stay in current
    # and electric norms; all centered differences of their weights vanish.
    equal_rows = [
        (0, sp.Rational(1), sp.Matrix([1, 2*I, -1, I]),
         sp.Matrix([2, -I, 1, 3+I])),
        (1, sp.Rational(5, 6), sp.Matrix([I, 1, 2, 1-I]),
         sp.Matrix([1, 3*I, -2, I])),
    ]
    records = []
    for N in (36, 39, 42, 45):
        t = N//3
        midpoint = N//2
        normalization = N**3*sp.Rational(13, 7)

        def arcs(r, s, u):
            return (r**(N-u-2)*s**(u-2)/normalization,
                    s**(N-u-2)*r**(u-2)/normalization)

        def ordinary(u):
            values = dict(c2=sp.Integer(0), c1=sp.Integer(0),
                          mixed=sp.Integer(0), gamma_mixed=sp.Integer(0),
                          electric_norm=sp.Integer(0))
            for p, r, s, current, electric in source_rows:
                forward, reverse = arcs(r, s, u)
                values["c2"] += (forward+reverse)*real_pair(current, current)
                values["c1"] -= (forward-reverse)*real_pair(current, gamma0*current)
                values["mixed"] += (forward+reverse)*real_pair(current, electric)
                values["gamma_mixed"] -= (
                    (forward-reverse)*real_pair(current, gamma0*electric)
                )
                values["electric_norm"] += (
                    (forward+reverse)*real_pair(electric, electric)
                )
            for p, r, current, electric in equal_rows:
                weight = r**(N-4)/normalization
                values["c2"] += weight*real_pair(current, current)
                values["mixed"] += weight*real_pair(current, electric)
                values["electric_norm"] += weight*real_pair(electric, electric)
            return values

        target = ordinary(t)
        before = ordinary(t-1)
        after = ordinary(t+1)
        mid = ordinary(midpoint)
        c2, c1 = target["c2"], target["c1"]
        G = h = tau1 = tau2 = q_current = first_current = 0
        second_current = first_electric = tau2_without_coth = 0
        rows = []
        for p, r, s, current, electric in source_rows:
            forward, reverse = arcs(r, s, t)
            sinh_gap = (r/s-s/r)/2
            weight = (forward-reverse)*sinh_gap
            gamma_weight = (forward+reverse)*sinh_gap
            coth = gamma_weight/weight
            a = real_pair(current, current)
            b = real_pair(current, gamma0*current)
            ee = real_pair(electric, electric)
            mixed = real_pair(current, electric)
            gamma_mixed = real_pair(current, gamma0*electric)
            assert weight > 0 and coth > 1
            assert abs(b) <= a
            G += weight*a
            h += gamma_weight*b
            tau1 -= weight*mixed
            tau2 += gamma_weight*gamma_mixed
            q_current += weight*b
            first_current += weight*(coth-1)*a
            second_current += weight*(coth**2-1)*a
            first_electric += weight*(coth-1)*ee
            tau2_without_coth += weight*gamma_mixed
            # The equivalent kernel uses only integer-power original arcs.
            zero(weight*(coth**2-1)-4*forward*reverse*sinh_gap/(forward-reverse))
            zero(weight*(coth-1)-2*reverse*sinh_gap)
            rows.append(dict(p=p, forward=forward, reverse=reverse,
                             current=current, electric=electric,
                             c2=(forward+reverse)*a, c1=-(forward-reverse)*b,
                             G=weight*a, h=gamma_weight*b,
                             tau1=-weight*mixed, tau2=gamma_weight*gamma_mixed))
        zero(G+(after["c2"]-before["c2"])/2)
        zero(h-(after["c1"]-before["c1"])/2)
        zero(tau1-(after["mixed"]-before["mixed"])/2)
        zero(tau2-(after["gamma_mixed"]-before["gamma_mixed"])/2)
        assert G > 0
        assert 0 < second_current < sp.Rational(2, t)*mid["c2"]
        assert 0 < first_current < mid["c2"]/t
        assert 0 < first_electric < mid["electric_norm"]/t
        assert 2*first_current < second_current
        assert abs(h-q_current) <= first_current
        mixed_error = tau2-tau2_without_coth
        assert mixed_error**2 <= first_current*first_electric
        assert mixed_error**2 < mid["c2"]*mid["electric_norm"]/t**2
        if N % 2 == 0:
            sharp_squared = (
                sp.Rational(4, (t+2)**2)
                * sp.Rational(t-2, t+2)**sp.Rational(t-2, 2)
            )
        else:
            sharp_squared = (
                sp.Rational(2, t+1)
                * sp.Rational(t-1, t+1)**sp.Rational(t-1, 2)
            )**2
        assert first_current**2 <= sharp_squared*mid["c2"]**2
        assert first_electric**2 <= sharp_squared*mid["electric_norm"]**2
        assert mixed_error**2 <= sharp_squared*mid["c2"]*mid["electric_norm"]

        numerator = G*tau2+h*tau1
        determinant = c1*tau2-c2*tau1
        numerator_comparison = G*tau2_without_coth+q_current*tau1
        determinant_comparison = c1*tau2_without_coth-c2*tau1
        zero(numerator-numerator_comparison-G*mixed_error-(h-q_current)*tau1)
        zero(determinant-determinant_comparison-c1*mixed_error)
        # These component bounds plus the exact preceding identities give
        # the manuscript's triangle bound without replacing its square root.
        assert (G*mixed_error)**2 <= (
            G**2*sharp_squared*mid["c2"]*mid["electric_norm"]
        )
        assert ((h-q_current)*tau1)**2 <= (
            tau1**2*sharp_squared*mid["c2"]**2
        )
        assert (determinant-determinant_comparison)**2 <= (
            c1**2*sharp_squared*mid["c2"]*mid["electric_norm"]
        )

        # Independently form every two-history product, including distinct
        # common momentum sectors and the entire ordinary zero-gap current.
        left_histories = [dict(p=row["p"], c1=row["c1"], c2=row["c2"],
                               G=row["G"], h=row["h"]) for row in rows]
        for p, r, current, electric in equal_rows:
            left_histories.append(dict(
                p=p, c1=sp.Integer(0),
                c2=r**(N-4)*real_pair(current, current)/normalization,
                G=sp.Integer(0), h=sp.Integer(0)))
        numerator_double = determinant_double = 0
        numerator_diagonal = determinant_diagonal = 0
        cross_momentum_pairs = 0
        for i, left in enumerate(left_histories):
            for j, right in enumerate(rows):
                pterm = left["G"]*right["tau2"]+left["h"]*right["tau1"]
                dterm = left["c1"]*right["tau2"]-left["c2"]*right["tau1"]
                numerator_double += pterm
                determinant_double += dterm
                if i == j:
                    numerator_diagonal += pterm
                    determinant_diagonal += dterm
                if left["p"] != right["p"] and (pterm != 0 or dterm != 0):
                    cross_momentum_pairs += 1
        zero(numerator_double-numerator)
        zero(determinant_double-determinant)
        assert cross_momentum_pairs > 0
        assert numerator_diagonal != numerator
        assert determinant_diagonal != determinant

        zero_gap_midpoint = sum(
            r**(N-4)*real_pair(current, current)/normalization
            for p, r, current, electric in equal_rows
        )
        assert 0 < zero_gap_midpoint < mid["c2"]
        current_zero_electric_midpoint = 0
        current_zero_electric_first = 0
        for row in rows:
            if row["current"] == sp.zeros(4, 1):
                p, r, s, current, electric = source_rows[rows.index(row)]
                mf, mr = arcs(r, s, midpoint)
                current_zero_electric_midpoint += (mf+mr)*real_pair(electric, electric)
                current_zero_electric_first += (
                    2*row["reverse"]*(r/s-s/r)/2*real_pair(electric, electric)
                )
        assert current_zero_electric_midpoint > 0
        assert current_zero_electric_first > 0
        assert mid["electric_norm"]-current_zero_electric_midpoint < mid["electric_norm"]
        assert first_electric-current_zero_electric_first < first_electric
        # With a falsely deleted reverse arc, coth becomes 1 and both
        # corrections vanish. The original corrections above are positive.
        assert all(row["reverse"] > 0 for row in rows)
        assert second_current != 0 and first_current != 0
        assert gamma0*rows[0]["current"] != rows[0]["current"]
        assert gamma0*rows[0]["current"] != -rows[0]["current"]
        records.append({
            "N": N, "t": t, "midpoint": midpoint,
            "complete_positive_gap_rows": len(rows),
            "ordered_equal_gap_rows": len(equal_rows),
            "common_momenta": sorted(set(row["p"] for row in rows)),
            "both_original_arcs_and_centered_difference_readouts": True,
            "complete_first_second_and_mixed_moment_bounds": True,
            "sharp_parity_constants_checked_without_floating_point": True,
            "both_original_product_error_identities": True,
            "all_independent_history_products": True,
            "cross_momentum_pairs_with_nonzero_product": cross_momentum_pairs,
            "current_zero_electric_norm_retained": True,
            "negative_controls_reverse_arc_equal_gap_and_diagonal_histories": True,
        })
    return records


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    result = {
        "status": "passed",
        "primary_exact_check_groups": 2,
        "scope": "exact algebra fixtures and complete four-spinor contractions",
        "actual_endpoint_supplier_established": False,
        "admissible_residual_sequence_established": False,
        "physical_haar_integral_evaluated": False,
        "physical_transfer_spectrum_evaluated": False,
        "completion_credit": 0,
        "groups": {
            "exact_scalar_kernels_and_parity_constants": exact_scalar_kernels(),
            "complete_original_source_and_two_history_contractions":
                complete_four_spinor_contractions(),
        },
    }
    receipt = {
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "result": result,
    }
    output = json.dumps(receipt, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        args.write_receipt.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
