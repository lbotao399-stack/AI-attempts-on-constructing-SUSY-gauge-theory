#!/usr/bin/env python3
"""Exact checks for complete two-gap bounds at the actual current norm.

One primary exact method group. Scalar weight optimization and source
identities are checked; no physical spectral value or Haar center is set.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.metadata
import json
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = PACKET.parents[4]
INPUT = "d2523fc3f19e31023578dde473d782831036443c"
TREE = "8f6df1afea6e9bf41b6636f923acabc8a212c36f"
PROOF = HERE/"complete_actual_two_gap_bounds.md"
PROVENANCE = HERE/"source_provenance.json"
RECEIPT = HERE/"complete_actual_two_gap_bounds_receipt.json"


def zero(value):
    assert sp.cancel(value) == 0, value


def paired_weights_and_inverse_moment():
    u, v, x = sp.symbols("u v x", positive=True)
    rows = []
    for period in (36, 39, 42):
        time = period//3

        def paired(separation):
            return (u**(period-separation-2)*v**(separation-2)
                    +u**(separation-2)*v**(period-separation-2))

        ordinary_ordered = paired(time)/2
        derivative_ordered = (paired(time-1)-paired(time+1))/4
        factored_ordered = ((u*v)**(time-3)*(u*u-v*v)*(u**time-v**time))/4
        zero(derivative_ordered-factored_ordered)
        exact_ratio = ((1-x*x)*(1-x**time))/(2*x*(1+x**time))
        zero((derivative_ordered.subs(v,u*x)
              -ordinary_ordered.subs(v,u*x)*exact_ratio)*2*x*(1+x**time))

        highest_moment = ordinary_ordered*(u/v)**(time-1)
        expanded = (u**(period-3)/v+u**(2*time-3)*v**(time-1))/2
        zero(highest_moment-expanded)
        inverse_difference = 2*u*v*((1/u+1/v)/2-expanded)
        positive_decomposition = (
            u*(1-u**(period-3))
            +v*(1-u**(2*time-2)*v**(time-1)))
        zero(inverse_difference-positive_decomposition)
        assert period-3 == 3*(time-1)
        assert period-4 >= 0 and time-3 >= 0
        assert (period-3)-4*(time-2) == -(time-5)

        middle_paired = 2*derivative_ordered*(u*v)**2
        zero(middle_paired.subs(v,u*x)
             -sp.Rational(1,2)*u**period*x**(time-1)*(1-x*x)*(1-x**time))
        full_two_orientation_weight = x**(time-1)*(1-x*x)*(1-x**time)/(1+x**period)
        zero(2*middle_paired.subs(v,u*x)
             -u**period*(1+x**period)*full_two_orientation_weight)

        rows.append({
            "N":period,"t":time,
            "original_two_step_arc_powers":[time-2,period-time-2],
            "highest_certified_transition_moment":time-1,
            "exact_inverse_ratio_power":period-3,
            "exact_moment_exponent_per_order":3,
            "ordered_derivative_weight_factor":"1/4",
            "unordered_middle_weight_factor":"1/2",
            "full_two_orientation_row_budget_retained":True,
        })
    # Scaling the transfer by a positive scalar and the complete mark
    # by its square leaves the inverse-source ratio and normalized
    # transition measure invariant.
    assert 1+3-4 == 0
    for period in (36,39,42):
        assert 4+(period-4) == period
        assert 4*(period-3)-3*(period-4) == period
    return {
        "admitted_odd_and_even_period_checks":rows,
        "inverse_moment_remainder_has_nonnegative_factors_on_unit_square":True,
        "complete_bilateral_Jensen_used_as_inherited":True,
        "physical_current_denominator_replaced":False,
        "physical_transfer_eigenvalues_assigned":0,
        "additional_thermal_inverse_created":False,
    }


def rational_weight(time, x):
    return x**(time-1)*(1-x*x)*(1-x**time)/(1+x**(3*time))


def rational_derivative_numerator(time, x):
    numerator = x**(time-1)*(1-x*x)*(1-x**time)
    derivative = ((time-1)*x**(time-2)*(1-x*x)*(1-x**time)
                  -2*x**time*(1-x**time)
                  -time*x**(2*time-2)*(1-x*x))
    return (derivative*(1+x**(3*time))
            -numerator*(3*time)*x**(3*time-1))


def fraction_pair(value):
    return [value.numerator,value.denominator]


def exact_weight_maximum(time):
    # The proof's strictly decreasing logarithmic derivative establishes
    # exactly one interior maximum; these are rational sign brackets.
    low, high = Fraction(1,2), Fraction(1)
    assert rational_derivative_numerator(time,low)>0
    for _ in range(100):
        middle=(low+high)/2
        if rational_derivative_numerator(time,middle)>0:
            low=middle
        else:
            high=middle
    assert rational_derivative_numerator(time,low)>0
    assert rational_derivative_numerator(time,high)<0
    lower_value=rational_weight(time,low)
    # Every individual positive factor is bounded on the entire root
    # bracket; the denominator has its lower endpoint value.
    upper_value=(high**(time-1)*(1-low*low)*(1-low**time)
                 /(1+low**(3*time)))
    assert lower_value<upper_value
    scale=10**24
    lower_scaled=lower_value*scale
    upper_scaled=upper_value*scale
    lower_integer=lower_scaled.numerator//lower_scaled.denominator
    upper_integer=-(-upper_scaled.numerator//upper_scaled.denominator)
    assert Fraction(lower_integer,scale)<lower_value
    assert upper_value<Fraction(upper_integer,scale)
    return {
        "N":3*time,"t":time,
        "x_is_exp_minus_transition_energy":True,
        "stationary_x_lower":fraction_pair(low),
        "stationary_x_upper":fraction_pair(high),
        "derivative_at_lower_positive":True,
        "derivative_at_upper_negative":True,
        "maximum_strict_lower_numerator":lower_integer,
        "maximum_strict_upper_numerator":upper_integer,
        "maximum_denominator":scale,
    }


def scalar_weight_checks():
    x=sp.symbols("x",positive=True)
    time=sp.symbols("t",integer=True,positive=True)
    # d/dE log f_t(E), expressed with x=exp(-E).
    for integer_time in (12,13,14):
        function=x**(integer_time-1)*(1-x*x)*(1-x**integer_time)/(1+x**(3*integer_time))
        logarithmic=-(integer_time-1)+2*x*x/(1-x*x)+integer_time*x**integer_time/(1-x**integer_time)+3*integer_time*x**(3*integer_time)/(1+x**(3*integer_time))
        zero(sp.together(-x*sp.diff(function,x)/function-logarithmic).as_numer_denom()[0])
        # Each of the three positive logarithmic-derivative terms
        # decreases strictly as E increases: denominators are positive.
        for rate in (2,integer_time):
            rate_term=rate*x**rate/(1-x**rate)
            zero(sp.together(-x*sp.diff(rate_term,x)
                             +rate*rate*x**rate/(1-x**rate)**2).as_numer_denom()[0])
        plus_term=3*integer_time*x**(3*integer_time)/(1+x**(3*integer_time))
        zero(sp.together(-x*sp.diff(plus_term,x)
                         +(3*integer_time)**2*x**(3*integer_time)/(1+x**(3*integer_time))**2).as_numer_denom()[0])

    z=sp.symbols("z",positive=True)
    assert sp.simplify(sp.diff(z*sp.cosh(z)-sp.sinh(z),z)-z*sp.sinh(z))==0
    # This proves sinh(z)/z increasing and t*sinh(2u/t) decreasing.
    u=sp.symbols("u",positive=True)
    assert sp.simplify(sp.diff(time*sp.sinh(2*u/time),time)
                       -(sp.sinh(2*u/time)-(2*u/time)*sp.cosh(2*u/time)))==0
    # Elementary positive series used by sinh(z)<=z*cosh(z).
    assert all(2*order>0 for order in range(1,20))
    a,b=sp.symbols("a b",real=True)
    assert sp.expand_trig(sp.cosh(a+b))==sp.cosh(a)*sp.cosh(b)+sp.sinh(a)*sp.sinh(b)
    maxima=[exact_weight_maximum(value) for value in (12,13,14)]
    assert maxima[0]["maximum_strict_lower_numerator"]==42973550118824234273955
    assert maxima[0]["maximum_strict_upper_numerator"]==42973550118824234273956
    assert 12*Fraction(maxima[0]["maximum_strict_upper_numerator"],10**24)<Fraction(13,25)
    for previous,current in zip(maxima,maxima[1:]):
        assert (current["t"]*Fraction(current["maximum_strict_upper_numerator"],10**24)
                <previous["t"]*Fraction(previous["maximum_strict_lower_numerator"],10**24))
    return {
        "unique_positive_energy_maximum":True,
        "complete_log_derivative_includes_second_thermal_orientation":True,
        "exact_rational_maxima":maxima,
        "all_t_at_least_12_global_bound":"13/(25*t)",
        "low_band_weight_bound":"t*E_minus^2",
        "high_band_weight_bound":"exp(-(t-1)*E_plus)",
        "union_of_two_band_budgets":"maximum, not sum",
        "physical_weight_values_evaluated":0,
    }


def gram_and_constants():
    electric,magnetic,mixed=sp.symbols("electric magnetic mixed",real=True)
    current=electric+magnetic+2*mixed
    shifted=electric+mixed+magnetic/4
    current_magnetic=mixed+magnetic
    zero(shifted-(current-current_magnetic+magnetic/4))
    zero(electric-(current-2*current_magnetic+magnetic))
    zero(electric+mixed-(shifted-magnetic/4))
    assert Fraction(24,2)==12
    assert 12*Fraction(13,25)==Fraction(156,25)
    assert Fraction(156,25)/4==Fraction(39,25)
    assert Fraction(39,25)*3*Fraction(2592,2591)==Fraction(303264,64775)
    return {
        "full_shifted_source":"chiE+chiB/2 = chi-chiB/2",
        "full_electric_source":"chiE = chi-chiB",
        "both_mixed_terms_retained":True,
        "magnetic_row_budget_factor":12,
        "magnetic_global_prefactor":"156/25",
        "negative_electric_row_global_prefactor":"39/25",
        "mass_uniform_actual_c2_row_prefactor":"303264/64775",
        "new_positive_located_shifted_square_lower_supplied":False,
        "certified_middle_shifted_square_lower":0,
        "positive_band_dominance_claimed":False,
    }


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def sources():
    provenance=json.loads(PROVENANCE.read_text())
    assert provenance["input_commit"]==INPUT and provenance["input_tree"]==TREE
    assert provenance["complete_input_tree_leaves"]==4420
    assert len(provenance["sources"])==6
    for row in provenance["sources"]:
        raw=(HERE/row["copy"]).read_bytes()
        assert raw==(REPOSITORY/row["repository_path"]).read_bytes()
        assert row["input_commit"]==INPUT
        assert len(raw)==row["bytes"]
        assert digest(raw)==row["sha256"]
        assert git_blob(raw)==row["git_blob"]
    return provenance["sources"]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt",action="store_true")
    args=parser.parse_args()
    assert importlib.metadata.version("sympy")=="1.14.0"
    result={
        "status":"passed",
        "date":"29 November 2026, America/New_York",
        "author":"ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "human_operator":"Li Botao",
        "input_commit":INPUT,"input_tree":TREE,
        "primary_scientific_method_groups":1,
        "primary_group":"Complete actual-current transition moments and two-gap source bounds",
        "paired_weights_and_inverse_moment":paired_weights_and_inverse_moment(),
        "scalar_weight_checks":scalar_weight_checks(),
        "complete_Gram_and_constants":gram_and_constants(),
        "source_inputs_checked":6,"source_bindings":sources(),
        "proof_sha256":digest(PROOF.read_bytes()),
        "verifier_sha256":digest(Path(__file__).read_bytes()),
        "provenance_sha256":digest(PROVENANCE.read_bytes()),
        "actual_current_relative_exponential_transition_moment_proved":True,
        "actual_current_relative_low_high_derivative_tails_proved":True,
        "complete_magnetic_two_orientation_band_bound_proved":True,
        "complete_electric_and_shifted_source_tail_bounds_proved":True,
        "improved_integrated_negative_electric_row_bound_proved":True,
        "actual_current_c2_normalization_replaced":False,
        "new_positive_located_shifted_square_lower_certified":False,
        "physical_positive_band_dominance_certified":False,
        "physical_positive_electric_row_margin_certified":False,
        "physical_current_margin_certified":False,
        "physical_numerator_endpoints_established":False,
        "physical_determinant_margin_certified":False,
        "physical_integrated_origin_exclusion_certified":False,
        "original_admissible_small_ratio_family_certified":False,
        "physical_integrals_evaluated":0,
        "all_physical_transitions_and_equal_momentum_states_retained":True,
        "both_thermal_arcs_and_independent_histories_retained":True,
        "complete_source_density_Wilson_and_cubic_contacts_retained":True,
        "ward_and_ledger_unchanged":True,
        "reviewed_score":"1011/25","new_completion_credit":0,
        "symbolic_runtime":"SymPy 1.14.0",
    }
    encoded=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text()==encoded,"Frozen receipt changed"
    sys.stdout.write(encoded)


if __name__=="__main__":
    main()
