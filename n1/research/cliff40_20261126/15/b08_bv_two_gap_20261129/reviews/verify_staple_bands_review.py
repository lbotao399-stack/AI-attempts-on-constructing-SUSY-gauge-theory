#!/usr/bin/env python3
"""Distinct exact bands review; no author program is imported.

Human: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
/root/staple_tensor_extension. Zero additional primary groups.
"""
from fractions import Fraction
from hashlib import sha1, sha256
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
INPUT = "d2523fc3f19e31023578dde473d782831036443c"
TREE = "8f6df1afea6e9bf41b6636f923acabc8a212c36f"


def binding(filesystem_path, **location):
    raw = filesystem_path.read_bytes()
    return {**location, "bytes": len(raw), "sha256": sha256(raw).hexdigest(),
            "git_blob": sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def exact_transition_checks():
    u, v, x = sp.symbols("u v x", positive=True)
    rows = []
    for period in (45, 48):
        time = period//3
        ordinary = (u**(time-2)*v**(2*time-2)
                    +u**(2*time-2)*v**(time-2))/2
        previous = (u**(time-3)*v**(2*time-1)
                    +u**(2*time-1)*v**(time-3))/2
        following = (u**(time-1)*v**(2*time-3)
                     +u**(2*time-3)*v**(time-1))/2
        derivative = sp.expand((previous-following)/2)
        expected = (u*v)**(time-3)*(u*u-v*v)*(u**time-v**time)/4
        assert sp.expand(derivative-expected) == 0
        moment = sp.expand(ordinary*(u/v)**(time-1))
        remainder = sp.expand(u+v-2*u*v*moment)
        positive = u*(1-u**(period-3))+v*(1-u**(2*time-2)*v**(time-1))
        assert sp.expand(remainder-positive) == 0
        assert period-3 == 3*(time-1)
        middle = sp.expand(2*derivative*(u*v)**2)
        full_weight = x**(time-1)*(1-x*x)*(1-x**time)/(1+x**period)
        assert sp.cancel(middle.subs(v, u*x)
                         -sp.Rational(1,2)*u**period*(1+x**period)*full_weight) == 0
        paired_ratio = (1-x*x)*(1-x**time)/(2*x*(1+x**time))
        assert sp.cancel(derivative.subs(v,u*x)/ordinary.subs(v,u*x)-paired_ratio) == 0
        assert derivative.subs(v,u) == 0
        assert (period-3)-4*(time-2) == -(time-5)
        rows.append({"N": period, "t": time,
                     "complete_ordered_derivative_factor": "1/4",
                     "complete_unordered_middle_factor": "1/2",
                     "complete_current_moment_exponent_per_order": 3,
                     "both_original_thermal_arcs": True,
                     "all_zero_energy_transitions_retained": True})
    return rows


def independent_sturm_maximum():
    x = sp.Symbol("x")
    expanded = (11-13*x**2-23*x**12+25*x**14
                -25*x**36+23*x**38+13*x**48-11*x**50)
    full_weight = x**11*(1-x*x)*(1-x**12)/(1+x**36)
    assert sp.cancel(sp.diff(full_weight,x)
                     -x**10*expanded/(1+x**36)**2) == 0
    polynomial = sp.Poly(sp.cancel(expanded/(1-x*x)), x)
    assert polynomial.degree() == 48
    assert polynomial.count_roots(sp.Rational(1,2), 1) == 1
    intervals = polynomial.intervals(eps=sp.Rational(1,10**32),
                                    inf=sp.Rational(1,2), sup=sp.Integer(1))
    assert len(intervals) == 1 and intervals[0][1] == 1
    lower, upper = intervals[0][0]
    assert polynomial.eval(lower)>0 and polynomial.eval(upper)<0
    low_value = sp.cancel(full_weight.subs(x, lower))
    upper_value = upper**11*(1-lower**2)*(1-lower**12)/(1+lower**36)
    denominator = 10**24
    strict_lower = 42973550118824234273955
    strict_upper = strict_lower+1
    assert sp.Rational(strict_lower,denominator) < low_value
    assert upper_value < sp.Rational(strict_upper,denominator)
    assert 12*sp.Rational(strict_upper,denominator) < sp.Rational(13,25)
    assert Fraction(12*13,25)/4*3*Fraction(2592,2591) == Fraction(303264,64775)
    assert Fraction(24,13)>Fraction(39,25)
    return {"expanded_stationary_polynomial_degree": 48,
            "exact_Sturm_roots_in_open_half_unit_interval": 1,
            "independent_stationary_interval": [
                [int(lower.p),int(lower.q)],[int(upper.p),int(upper.q)]],
            "strict_maximum_interval": [strict_lower,strict_upper,denominator],
            "all_t_magnetic_weight_bound": "13/(25*t)",
            "mass_cap_row_coefficient": "303264/64775",
            "previous_negative_budget_strictly_improved": True,
            "physical_spectral_values_assigned": 0}


def complete_gram_expansion():
    electric, mixed, magnetic = sp.symbols("A C magnetic", real=True)
    gram = sp.Matrix([[electric,mixed],[mixed,magnetic]])
    original = sp.Matrix([1,1])
    shifted = sp.Matrix([1,sp.Rational(1,2)])
    bare_electric = sp.Matrix([1,0])
    bare_magnetic = sp.Matrix([0,1])
    assert original-bare_magnetic == bare_electric
    assert original-bare_magnetic/2 == shifted
    assert sp.expand((shifted.T*gram*shifted)[0]-magnetic/4-(electric+mixed)) == 0
    assert (bare_electric.T*gram*bare_magnetic)[0] == mixed
    return {"both_original_mixed_entries_retained": True,
            "same_actual_c2_in_all_band_bounds": True,
            "shared_magnetic_union_budget": "maximum of band suprema",
            "positive_prescribed_middle_band_lower_inferred": False}


def independent_results():
    return {"complete_transition_algebra": exact_transition_checks(),
            "independent_exact_stationary_isolation": independent_sturm_maximum(),
            "complete_original_Gram": complete_gram_expansion(),
            "passed": True, "additional_primary_groups": 0}


def main():
    result = json.loads((HERE/"staple_bands_review.json").read_text())
    assert result["input_commit"] == INPUT and result["input_tree"] == TREE
    assert result["new_completion_credit"] == result["additional_primary_groups"] == 0
    for row in result["bindings"]:
        assert binding(PACKET/row["path"], path=row["path"]) == row
    assert result["review_document_sha256"] == sha256((HERE/"staple_bands_review.md").read_bytes()).hexdigest()
    assert result["review_verifier_sha256"] == sha256(Path(__file__).read_bytes()).hexdigest()
    assert result["independent_exact_results"] == independent_results()
    print(json.dumps({"passed": True, "review_bindings_checked": len(result["bindings"]),
                      "additional_primary_groups": 0,
                      "positive_prescribed_middle_band_lower_inferred": False},
                     sort_keys=True))


if __name__ == "__main__":
    main()

