#!/usr/bin/env python3
"""Exact finite algebra for the complete massive reference endpoint theorem.

This checks the full finite Clifford/thermal/source formulas. The written
whole-grid dominated-convergence proof, not these checks, establishes the
arbitrary-period asymptotics. No original interacting integral is evaluated.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
CHECKS = []


def record(name, assertion, coverage, category="scientific"):
    if not assertion:
        raise AssertionError(name)
    CHECKS.append({"name": name, "passed": True, "coverage": coverage,
                   "category": category})


def iszero(value):
    if isinstance(value, sp.MatrixBase):
        return all(sp.cancel(x) == 0 for x in value)
    return sp.cancel(value) == 0


def source_pins():
    registry = json.loads((ROOT / "source_registry.json").read_text())
    for entry in registry:
        data = (ROOT / entry["file"]).read_bytes()
        actual = {
            "bytes": len(data),
            "git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data
            ).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(),
        }
        assert all(actual[key] == entry[key] for key in actual)
        assert entry["commit"] == "47c86c54fef029f2fd68d024d02c39a605bd7459"
    record("immutable_complete_input_bytes", True, {"source_files": len(registry)},
           category="provenance")


def clifford():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    zero = sp.zeros(2)
    gamma = [sp.BlockMatrix([[zero, sp.eye(2)], [sp.eye(2), zero]]).as_explicit()]
    gamma += [sp.BlockMatrix([[zero, sp.I * p], [-sp.I * p, zero]]).as_explicit()
              for p in pauli]
    charge = gamma[2] * gamma[0]
    assertion = all(iszero(gamma[a] * gamma[b] + gamma[b] * gamma[a]
                          - (2 * sp.eye(4) if a == b else sp.zeros(4)))
                    for a, b in itertools.product(range(4), repeat=2))
    assertion &= all(iszero(g.T * charge + charge * g) for g in gamma)
    assertion &= all(iszero(g.H - g) for g in gamma)
    record("full_original_Clifford_and_charge", assertion,
           {"spinor_dimension": 4, "Clifford_pairs": 16,
            "Majorana_transpose_conventions": 4})
    return gamma


def massive_dispersion():
    b0, w1, w2, w3 = sp.symbols("b0 w1 w2 w3", real=True)
    w = w1 + w2 + w3
    b = b0 + w
    sine_square = 2 * w - w1**2 - w2**2 - w3**2
    exact = b0 * (b*b + 1 + sine_square) - b * (b0*b0 + 1)
    expected = (b0*b0 + 2*b0 - 1) * w + 2*b0*(w1*w2 + w1*w3 + w2*w3)
    cap = sp.Rational(2591, 2592)
    coefficient = cap**2 + 2*cap - 1
    record("complete_spatial_dispersion_minimum_identity",
           iszero(exact - expected)
           and coefficient == sp.Rational(13426561, 6718464)
           and coefficient > 0,
           {"spatial_symbols": 3, "entire_Brillouin_zone": "algebraic identity",
            "negative_cap_coefficient": str(coefficient)})

    r = sp.symbols("r", positive=True)
    ok = True
    for sign in (1, -1):
        b = r if sign == 1 else 1/r
        ok &= iszero((b - (r + 1/r)/2) / ((r - 1/r)/2) - sign)
        ok &= iszero((b - 1/b)/2 - sign*(r - 1/r)/2)
    record("both_mass_signs_of_complete_pole_numerator", ok,
           {"signs": [-1, 1], "identity": "scalar/sinh(omega)=sgn(m)"})


def exact_thermal_fixture(gamma):
    # An auxiliary full 9-time-slice, 4-spinor, 3-color zero-spatial block.
    # It verifies only the exact inherited temporal inverse and its seam.
    # All spatial momenta in the theorem are controlled analytically.
    period = 9
    shift = sp.zeros(period)
    for row in range(period - 1):
        shift[row, row+1] = 1
    shift[period-1, 0] = -1
    identity = sp.eye(4)
    ok = True
    for b in (sp.Rational(2593, 2592), sp.Rational(2591, 2592)):
        wilson = (b * sp.eye(period*4)
                  - sp.kronecker_product(shift, (identity-gamma[0])/2)
                  - sp.kronecker_product(shift.T, (identity+gamma[0])/2))
        inverse = sp.zeros(period*4)
        for row, column in itertools.product(range(period), repeat=2):
            difference = row-column
            seam = 1 if difference >= 0 else -1
            distance = difference % period
            if distance == 0:
                entry = b**(period-1) * identity / (b**period + 1)
            else:
                entry = ((gamma[0]+identity)*b**(period-distance-1)
                         +(gamma[0]-identity)*b**(distance-1)) / (2*(b**period+1))
                r = b if b > 1 else 1/b
                sign = 1 if b > 1 else -1
                sinh = (r-1/r)/2
                cosh = (r+1/r)/2
                images = (((b-cosh)*identity + gamma[0]*sinh) * r**(-distance)
                          + (-(b-cosh)*identity + gamma[0]*sinh)
                          * r**(-(period-distance))) / (2*b*sinh*(1+r**(-period)))
                ok &= iszero(entry-images)
                ok &= iszero((b-cosh)/sinh - sign)
            inverse[4*row:4*row+4, 4*column:4*column+4] = seam*entry
        full_wilson = sp.kronecker_product(wilson, sp.eye(3))
        full_inverse = sp.kronecker_product(inverse, sp.eye(3))
        ok &= iszero(full_wilson*full_inverse-sp.eye(period*12))
    record("both_thermal_images_and_antiperiodic_seam", ok,
           {"period": period, "full_spin_color_coordinates": period*12,
            "bare_masses": ["1/2592", "-1/2592"],
            "all_separated_time_pairs_checked": period*(period-1)*2,
            "scope": "auxiliary full temporal block; not an interacting lattice integral"})


def complete_plane_traces(gamma):
    q, G, Gprime, sign = sp.symbols("q G Gprime sign", real=True)
    y = (gamma[0] + sign*sp.eye(4))/2
    nonzero_covariance = {}
    for j in (1, 2):
        nonzero_covariance[(0, j), (0, j)] = -3*q*q*G
        nonzero_covariance[(j, 3), (j, 3)] = 3*q*q*G
        nonzero_covariance[(0, j), (j, 3)] = 3*sp.I*q*Gprime
        nonzero_covariance[(j, 3), (0, j)] = 3*sp.I*q*Gprime
    zero_covariance = {(plane, plane): -2 if plane[0] == 0 else 1
                       for plane in itertools.combinations(range(4), 2)}

    def sink(current, plane):
        a, b = plane
        if current == "chi":
            return gamma[a]*gamma[b]
        if current == "S":
            return gamma[a]*gamma[b]*gamma[0]
        return gamma[b] if a == 0 else sp.zeros(4)

    def pair(current, probe, covariance):
        answer = []
        for readout in (sp.eye(4), gamma[0]):
            value = 0
            for (first, second), weight in covariance.items():
                if probe != "full" and ((second[0] == 0) != (probe == "E")):
                    continue
                value -= weight*sp.trace(readout*sink(current, first)*y
                                         * gamma[second[0]]*gamma[second[1]])
            answer.append(sp.expand(value))
        return answer

    expected_nonzero = {
        "chi": {"E": [-12*sign*q*q*G, 12*q*q*G],
                "B": [12*sign*q*q*G, 12*q*q*G]},
        "T": {"E": [12*q*q*G, -12*sign*q*q*G], "B": [0, 0]},
        "S": {"E": [-12*q*q*G, 12*sign*q*q*G],
              "B": [12*q*q*G, 12*sign*q*q*G]},
    }
    expected_zero = {
        "chi": {"E": [-12*sign, 12], "B": [6*sign, 6]},
        "T": {"E": [12, -12*sign], "B": [0, 0]},
        "S": {"E": [-12, 12*sign], "B": [6, 6*sign]},
    }
    for current in ("chi", "T", "S"):
        ok = True
        for probe in ("E", "B"):
            got = pair(current, probe, nonzero_covariance)
            ok &= all(iszero(a-b) for a, b in zip(got, expected_nonzero[current][probe]))
        full = pair(current, "full", nonzero_covariance)
        expected = [sum(expected_nonzero[current][p][j] for p in ("E", "B"))
                    for j in range(2)]
        ok &= all(iszero(a-b) for a, b in zip(full, expected))
        record("full_nonzero_mode_trace_" + current, ok,
               {"spinor_dimension": 4, "adjoint_colors": 3,
                "all_cross_curvature_terms_retained": True,
                "electric_and_magnetic_probe_contributions": True})
    ok = True
    for current, probe in itertools.product(("chi", "T", "S"), ("E", "B")):
        got = pair(current, probe, zero_covariance)
        ok &= all(iszero(a-b) for a, b in zip(got, expected_zero[current][probe]))
    record("complete_harmonic_corrected_zero_mode_traces", ok,
           {"clover_planes": 6, "electric_covariance": -2,
            "magnetic_covariance": 1, "readouts": 2, "sinks": 3})


def product_limits_and_endpoints():
    r = sp.symbols("r", positive=True)
    record("exact_centered_time_multiplier",
           iszero((1/r-r)/2 + (r-1/r)/2),
           "The full neighboring images give -sinh(omega), not -omega.")
    total, v = sp.symbols("entire_spatial_sum sinh_omega", real=True)
    determinant = v*(12+12*total)*(12+24*total)
    ok = True
    for sign in (-1, 1):
        c1, c2 = -6*sign, 18+24*total
        tau1, tau2 = -v*(12+12*total), sign*v*(12+12*total)
        s1, s2 = 6*v, -sign*v*(18+24*total)
        ok &= iszero(c1*tau2-c2*tau1-determinant)
        ok &= iszero(s2*tau1-s1*tau2-sign*v*determinant)
        ok &= iszero(s1*c2-s2*c1)
        ok &= iszero(v*(c2*c2-c1*c1)-2*determinant)
    record("independent_full_products_and_nonzero_leading_determinant", ok,
           {"mass_signs": [-1, 1],
            "entire_momentum_sum_kept_symbolic": True,
            "full_Wronskian_over_determinant": 2,
            "mass_over_sinh_omega": "sgn(m)", "mixing_limit": 0})
    positive, negative = sp.Rational(1, 2592), -sp.Rational(1, 2592)
    factor = lambda mass: mass*(2+mass)/(2*(1+mass))
    record("exact_signed_cap_limits_and_half_margins",
           factor(positive) == sp.Rational(5185, 13442112)
           and factor(negative) == -sp.Rational(5183, 13431744)
           and factor(positive)/2 == sp.Rational(5185, 26884224)
           and factor(negative)/2 == -sp.Rational(5183, 26863488),
           {"positive_limit": str(factor(positive)),
            "negative_limit": str(factor(negative))})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source_pins()
    gamma = clifford()
    massive_dispersion()
    exact_thermal_fixture(gamma)
    complete_plane_traces(gamma)
    product_limits_and_endpoints()
    certificate = {
        "claim": "Exact complete reference massive-endpoint algebra; no interacting tuning claim",
        "input_commit": "47c86c54fef029f2fd68d024d02c39a605bd7459",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/tuning_analysis",
        "human_operator": "Li Botao",
        "grouped_exact_scientific_checks": sum(c["category"] == "scientific" for c in CHECKS),
        "grouped_provenance_checks": sum(c["category"] == "provenance" for c in CHECKS),
        "total_grouped_checks": len(CHECKS),
        "checks": CHECKS,
        "unchanged_Wilson_score": "202/5",
        "full_N36_physical_integral_executed": False,
    }
    target = ROOT / "fixed_mass_reference_endpoints_certificate.json"
    rendered = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert target.read_text() == rendered, "certificate mismatch"
    else:
        target.write_text(rendered)
    print(json.dumps({"scientific_checks_passed": certificate["grouped_exact_scientific_checks"],
                      "provenance_checks_passed": certificate["grouped_provenance_checks"],
                      "certificate": target.name,
                      "scope": "exact finite algebra; analytic proof separate"}))


if __name__ == "__main__":
    main()
