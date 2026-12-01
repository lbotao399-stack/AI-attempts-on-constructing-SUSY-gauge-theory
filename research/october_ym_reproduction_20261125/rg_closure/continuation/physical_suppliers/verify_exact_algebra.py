#!/usr/bin/env python3
"""Finite rational identities for the handwritten packet refinement.

No numerical real functions, source compilation, analytic premise validation,
physical measure test, or supersymmetric-closure claim is performed.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path


class Polynomial:
    """Sparse rational Laurent polynomials with canonical monomials."""

    def __init__(self, terms=None):
        self.terms = {
            monomial: Fraction(coefficient)
            for monomial, coefficient in (terms or {}).items()
            if coefficient
        }

    @staticmethod
    def scalar(value):
        return Polynomial({(): Fraction(value)})

    @staticmethod
    def variable(name, exponent=1):
        return Polynomial({((name, exponent),): Fraction(1)})

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Polynomial) else Polynomial.scalar(value)

    def __add__(self, other):
        result = dict(self.terms)
        for monomial, coefficient in self.coerce(other).terms.items():
            result[monomial] = result.get(monomial, Fraction(0)) + coefficient
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({monomial: -value for monomial, value in self.terms.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        result = {}
        for left, left_coefficient in self.terms.items():
            for right, right_coefficient in self.coerce(other).terms.items():
                powers = dict(left)
                for name, exponent in right:
                    powers[name] = powers.get(name, 0) + exponent
                monomial = tuple(sorted((name, exponent) for name, exponent in powers.items() if exponent))
                result[monomial] = result.get(monomial, Fraction(0)) + left_coefficient * right_coefficient
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        result = Polynomial.scalar(1)
        for _ in range(exponent):
            result = result * self
        return result

    def data(self):
        return [
            {
                "powers": dict(monomial),
                "coefficient": f"{coefficient.numerator}/{coefficient.denominator}",
            }
            for monomial, coefficient in sorted(self.terms.items())
        ]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_certificate():
    identities = []

    def check(name, left, right, interpretation):
        left = Polynomial.coerce(left)
        right = Polynomial.coerce(right)
        difference = left - right
        if difference.terms:
            raise AssertionError((name, difference.data()))
        identities.append({
            "name": name,
            "left_coefficients": left.data(),
            "right_coefficients": right.data(),
            "difference_coefficients": difference.data(),
            "scope": interpretation,
        })

    var = Polynomial.variable
    a, j, m, chord, curvature = (var(name) for name in ("a", "J", "M", "chord", "curvature_norm"))
    check(
        "curvature_nonnegative_combination",
        4*m**2 - 3*a*chord**2,
        4*(m**2-a*curvature**2) + a*(4*curvature**2-3*chord**2),
        "The two right summands are nonnegative only under the handwritten theorem's hypotheses.",
    )
    check(
        "quartic_lifting_factorization",
        16*m**4 - 9*a**2*chord**4,
        (4*m**2-3*a*chord**2)*(4*m**2+3*a*chord**2),
        "Difference of squares; order preservation is argued in the proof.",
    )
    check(
        "source_quartic_witness",
        a*(Fraction(1, 2)*j)*16*var("a", -2)*m**4,
        8*j*var("a", -1)*m**4,
        "Uses a>0 and (sqrt(a))^4=a^2 in the handwritten interpretation.",
    )
    check(
        "improved_quartic_witness",
        a*(Fraction(1, 2)*j)*Fraction(16, 9)*var("a", -2)*m**4,
        Fraction(8, 9)*j*var("a", -1)*m**4,
        "The same identity applies to the positive source coefficient b.",
    )
    x, y, z = (var(name) for name in ("source_X", "source_Y", "source_Z"))
    improved = Fraction(1, 9)*x + Fraction(1, 9)*y + 2*z
    check("whole_witness_reduction", x+y+2*z-improved, Fraction(8, 9)*(x+y), "Nonnegative when source X,Y are nonnegative.")
    check("fine_row_common_bound_gap", improved-(Fraction(1, 9)*x+2*z), Fraction(1, 9)*y, "Fine row retains both quadratic terms.")
    check("noise_row_common_bound_gap", improved-(Fraction(1, 9)*y+z), Fraction(1, 9)*x+z, "Noise row retains its quadratic term.")
    v, w = (var(name) for name in ("v", "w"))
    check("ticket_difference_of_squares", v**2-w**2, (v-w)*(v+w), "Reverse triangle and norm bounds remain mathematical inputs.")
    ld_m, ld_v = (var(name) for name in ("letters_LD_M", "letters_LD_V"))
    check("all_mismatch_channels", ld_m+ld_m+Fraction(1, 2)*ld_v+Fraction(1, 2)*ld_v, 2*ld_m+ld_v, "Both Boolean channels of both L and D are counted.")
    p, cond, sweep, normal, chart, free, tickets = (var(name) for name in ("bill", "abs_condensation", "condensation_sweep", "chart_sweep", "chart_scale", "free_sweep", "tickets"))
    upper = (cond*sweep+normal+chart*free+tickets)*p**5
    actual = (cond*sweep+normal+tickets)*p**4+chart*free*p**5
    check("upkeep_fifth_power_gap", upper-actual, (cond*sweep+normal+tickets)*p**4*(p-1), "Nonnegative for bill>=1 and nonnegative source costs.")
    check("small_bill_last_step", 7*v**2-(2+5*v**2), 2*(v**2-1), "Nonnegative for v=log(betaF)>=1.")
    radical, level = (var(name) for name in ("radical", "nonnegative_log_level"))
    root = Fraction(1, 2)*(5+radical)
    check("threshold_root_relation", 2*root**2-10*root-level, Fraction(1, 2)*(radical**2-25-2*level), "Zero under radical^2=25+2*level; nonnegative square root used in the proof.")
    check("threshold_monotonicity", (2*w**2-10*w)-(2*v**2-10*v), 2*(w-v)*(w+v-5), "Nonnegative for w>=v>=5.")
    gain, expense = var("physical_gain"), var("packet_expense")
    check("retained_half_gain", expense-gain+Fraction(1, 2)*gain, expense-Fraction(1, 2)*gain, "Nonpositive only after the scalar absorption theorem is applied.")

    fourth_powers = {str(value): value**4 for value in (403, 603, 605, 405, 613, 25)}
    expected = {
        "403": 26376683281, "603": 132211504881, "605": 133974300625,
        "405": 26904200625, "613": 141202341361, "25": 390625,
    }
    assert fourth_powers == expected
    assert 7**5 == 16807
    assert 4*7**5 == 67228
    assert Fraction(1, 2)*Fraction(16, 9) == Fraction(8, 9)
    assert Fraction(8, 9)/8 == Fraction(1, 9)
    assert Fraction(1, 2)*Fraction(1, 2) == Fraction(1, 4)
    assert Fraction(4, 1)*Fraction(1, 4) == 1

    directory = Path(__file__).resolve().parent
    derivation = (directory / "packet_energy_derivation.md").read_text()
    for base, value in expected.items():
        assert f"{base}^4 = {value}" in derivation
    return {
        "schema": "october-ym-packet-exact-algebra-v1",
        "status": "passed",
        "scientific_scope": "Finite exact rational Laurent-polynomial identities and integer constants only.",
        "not_checked": [
            "Infinite-dimensional or volume-uniform analytic premises",
            "Norm/logarithm/exponential order implications",
            "Fresh Lean replay or official acceptance",
            "Joint warning/molecule integration",
            "Supersymmetric construction or milestone scoring",
        ],
        "research_input": "42404cfdde804e3fbac854066dbb43e9c1c7cae3",
        "source_review_commit": "b379615f559643d30b49fb2e05e1efb83d755fc8",
        "program_sha256": digest(Path(__file__)),
        "proof_documents_sha256": {
            name: digest(directory / name)
            for name in ("packet_energy_derivation.md", "quantitative_improvements.md")
        },
        "rational_polynomial_identities": len(identities),
        "identities": identities,
        "fourth_power_constants": fourth_powers,
        "fifth_power_of_seven": 7**5,
        "absorption_log_coefficient": 4*7**5,
        "curvature_charge_ratio": "1/9",
        "unchanged_quadratic_residual_ratio": "1/1",
        "retained_physical_gain_ratio": "1/2",
        "retained_monitor_coefficient": "1/4",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    certificate = build_certificate()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    payload = (json.dumps(certificate, ensure_ascii=False, indent=2, sort_keys=True)+"\n").encode()
    args.output.write_bytes(payload)
    print(json.dumps({
        "status": certificate["status"],
        "rational_polynomial_identities": certificate["rational_polynomial_identities"],
        "fourth_power_constants": len(certificate["fourth_power_constants"]),
        "certificate_sha256": hashlib.sha256(payload).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
