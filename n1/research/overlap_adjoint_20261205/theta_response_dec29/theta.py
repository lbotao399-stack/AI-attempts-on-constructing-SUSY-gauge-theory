"""Exact finite-volume observables for the adjoint overlap regulator.

Input rows are [mass power, absolute half-index, combined weight].
Both signs of a nonzero index are ALREADY included in that weight.
Different external backgrounds must have the same normalization.
See README.md for the JSON format and the scope of these checks.
"""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import factorial

import sympy as s

LABELS = tuple(product(range(2), repeat=3))
m, x = s.symbols("m x", real=True)  # x = cos(theta/2)


def bit_dot(a, b):
    return sum(i*j for i, j in zip(a, b)) % 2


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (str, int, Fraction, s.Rational)):
        raise ValueError("Use integers or exact fractions")
    ratio = Fraction(str(value))
    return s.Rational(ratio.numerator, ratio.denominator)


def spectrum(positive_zeros, negative_zeros, pairs, weight=1):
    """One full field. pairs stores u=|z|^2 once per nonreal quartet.

    The two counts are complex zero dimensions. Eigenvalues +1 are inert.
    Grouping by absolute charge yields the cosine part, exact after reflection
    averaging with the same gauge weight. This does not integrate the links.
    """
    if any(type(k) is not int or k < 0 or k % 2
           for k in (positive_zeros, negative_zeros)):
        raise ValueError("Each chiral nullity must be even")
    j = (positive_zeros + negative_zeros)//2
    n = abs(positive_zeros - negative_zeros)//2
    coeff = [rational(weight)]
    if coeff[0] < 0:
        raise ValueError("Negative weight")
    for value in pairs:
        u = rational(value)
        if not 0 < u < 1:
            raise ValueError("Supply exact zeros separately and omit unit factors")
        new = [s.S.Zero]*(len(coeff)+1)
        for i, c in enumerate(coeff):
            new[i] += u*c
            new[i+1] += (1-u)*c
        coeff = new
    return [(j+2*i, n, c) for i, c in enumerate(coeff)]


def table(rows, parity):
    """Validate the index and mass selection rules. The empty sector is legal."""
    weights = defaultdict(lambda: s.S.Zero)
    for j, n, raw in rows:
        c = rational(raw)
        if (type(j) is not int or type(n) is not int or not j >= n >= 0
                or j % 2 != parity or n % 2 != parity or c < 0):
            raise ValueError("Invalid mass power, absolute half-index or weight")
        weights[j, n] += c
    return dict(weights)


def polynomial(weights):
    """The undivided vacuum integral as a polynomial in m and x."""
    return s.Add(*(c*m**j*s.chebyshevt(n, x) for (j, n), c in weights.items()))


def transform(sectors):
    """All eight real character sums for one fixed magnetic label."""
    if set(sectors) != set(LABELS):
        raise ValueError("Need all eight temporal twists, including any empty ones")
    return {e: s.Add(*[(-1)**bit_dot(e, k)*sectors[k] for k in LABELS])/8
            for e in LABELS}


def crossing(magnetic, sectors):
    """Exact gap of the e=0 and e=magnetic amplitudes and its small-mass window."""
    if magnetic not in LABELS or not any(magnetic) or set(sectors) != set(LABELS):
        raise ValueError("Need nontrivial magnetic flux and all temporal twists")
    odd = [sectors[k] for k in LABELS if bit_dot(magnetic, k)]
    a = sum(w.get((1, 1), s.S.Zero) for w in odd)
    g = sum(sum(w.values(), s.S.Zero) for w in odd)
    split = s.Add(*(polynomial(w) for w in odd))/4
    return {"difference": s.expand(split),
            "theta_slope_at_pi": s.expand(-s.diff(split, x).subs(x, 0)/2),
            "linear_cosine_coefficient": a/4,
            "sufficient_m_squared_upper_exclusive": a/(3*g) if g else s.S.Zero}


def vacuum(weights):
    """Shape from untwisted coefficients, volume in lattice cells."""
    r0 = weights.get((0, 0), s.S.Zero)
    r1 = weights.get((2, 2), s.S.Zero)/2
    r2 = weights.get((4, 4), s.S.Zero)/2
    if r0 <= 0 or r1 <= 0:
        raise ValueError("Need positive massless and minimally saturated unit sectors")
    return {"R0": r0, "R1": r1, "R2": r2,
            "V_chi_m2": 2*r1/r0,
            "V_free_energy_m4_one_minus_cos_theta":
                weights.get((4, 2), 0)/r0 - 2*weights.get((2, 0), 0)*r1/r0**2,
            "V_free_energy_m4_one_minus_cos_2theta": 2*r2/r0 - r1**2/r0**2,
            "pair_ratio": 2*r0*r2/r1**2,
            "b2_limit": -s.Rational(1, 12),
            "b2_m2": r1/(2*r0) - r2/r1}


def finite_mass(weights, mass):
    """Zero-angle observables. Includes ALL charges and all powers."""
    value = rational(mass)
    if value <= 0:
        raise ValueError("Mass must be positive")
    by_charge = defaultdict(lambda: s.S.Zero)
    for (j, n), c in weights.items():
        if n % 2:
            raise ValueError("Use the untwisted table")
        by_charge[n//2] += c*value**j
    z = sum(by_charge.values(), s.S.Zero)
    if not z or not by_charge[1]:
        raise ValueError("The absolute unit-charge weight must be positive")
    second, fourth = (sum(k**j*c for k, c in by_charge.items())/z for j in (2, 4))
    result = {"V_chi": second, "b2": -(fourth-3*second**2)/(12*second),
              "measured_pair_ratio": 4*by_charge[0]*by_charge[2]/by_charge[1]**2}
    # The leading term is a lower bound. The total coefficient mass G
    # bounds the discarded positive tail after division by m^(2k).
    if value <= 1:
        g = sum(weights.values(), s.S.Zero)
        bounds = []
        for k in range(3):
            high = by_charge[k]/((1 if k == 0 else 2)*value**(2*k))
            bounds.append((max(s.S.Zero, high-value**2*g), high))
        (a, b), (c, d), (e, f) = bounds
        result["pair_ratio_lower"] = 2*a*e/d**2
        result["pair_ratio_upper"] = 2*b*f/c**2 if c else s.oo
    return result


def minimal_mark(positive_zeros, negative_zeros, pairs, mass):
    """Conditional probability of minimal saturation on an untwisted field.

    Return (absolute charge, probability). No auxiliary sampling needed.
    """
    mu = rational(mass)
    if mu <= 0:
        raise ValueError("Positive reference mass required")
    if any(type(k) is not int or k < 0 or k % 2 for k in (positive_zeros, negative_zeros)):
        raise ValueError("Each chiral nullity must be even")
    index = abs(positive_zeros-negative_zeros)
    if index % 4:
        raise ValueError("Expected a trivial center background")
    keep = s.S.Zero if positive_zeros and negative_zeros else s.S.One
    for value in pairs:
        u = rational(value)
        if not 0 < u < 1:
            raise ValueError("Supply exact zeros separately and omit unit factors")
        keep *= u/(u+(1-u)*mu**2)
    return index//4, keep


def marked_ratio(totals, samples=None, alpha="1/20"):
    """Ratio of three minimal-event probabilities. Exact data or empirical totals.

    For empirical totals, samples includes failures and higher charges. Coverage
    requires independent draws from the true positive-mass law. Totals can also
    be sums of conditional probabilities. The point estimate is a plug-in ratio.
    """
    p = [rational(v) for v in totals]
    if len(p) != 3 or min(p) < 0:
        raise ValueError("Need three nonnegative totals for |q|=0,1,2")
    result = {"pair_ratio": 4*p[0]*p[2]/p[1]**2 if p[1] else None}
    if samples is None:
        return result
    level = rational(alpha)
    if type(samples) is not int or samples < 1 or sum(p) > samples or not 0 < level < 1:
        raise ValueError("Invalid sample count, totals or failure probability")
    # Union bound on three Chebyshev intervals with variance at most 1/4.
    radius = s.sqrt(3/(4*level*samples))
    lo = [max(s.S.Zero, v/samples-radius) for v in p]
    hi = [min(s.S.One, v/samples+radius) for v in p]
    result.update({"lower": 4*lo[0]*lo[2]/hi[1]**2,
                   "upper": 4*hi[0]*hi[2]/lo[1]**2 if lo[1] else s.oo,
                   "coverage_at_least": 1-level})
    return result


def hierarchy(weights, order):
    """n! R_n R_0^(n-1) / R_1^n, and the corresponding two benchmarks."""
    if type(order) is not int or order < 1:
        raise ValueError("Order must be positive")
    summary = vacuum(weights)
    rn = weights.get((2*order, 2*order), s.S.Zero)/2
    return {"measured": factorial(order)*rn*summary["R0"]**(order-1)/summary["R1"]**order,
            "independent": s.S.One,
            "two_branches": s.Rational(2**order*factorial(order), factorial(2*order))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON of exact, reflection-paired coefficients")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as handle:
        data = json.load(handle)
    if data["mode"] == "vacuum":
        w = table(data["rows"], 0)
        result = vacuum(w)
        if "mass" in data:
            result.update(finite_mass(w, data["mass"]))
    elif data["mode"] == "marks":
        result = marked_ratio(data["totals"], data.get("samples"), data.get("alpha", "1/20"))
    elif data["mode"] == "flux":
        b = tuple(map(int, data["magnetic"]))
        sectors = {}
        for code, rows in data["twists"].items():
            k = tuple(map(int, code))
            sectors[k] = table(rows, bit_dot(b, k))
        result = crossing(b, sectors)
    else:
        raise ValueError("Expected vacuum, marks or flux")
    print(json.dumps(result, default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
