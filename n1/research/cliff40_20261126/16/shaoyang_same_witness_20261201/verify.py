#!/usr/bin/env python3
"""Exact finite replays and negative controls; no interacting integration."""
from __future__ import annotations

from dataclasses import dataclass
import copy
from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("p12_witness", HERE / "witness.py")
w = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def must_reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError("invalid input was accepted")


@dataclass(frozen=True)
class C:
    re: F = F(0)
    im: F = F(0)

    @staticmethod
    def make(x):
        return x if isinstance(x, C) else C(F(x), F(0))

    def __add__(self, other):
        z = C.make(other)
        return C(self.re+z.re, self.im+z.im)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-C.make(other))

    def __rsub__(self, other):
        return C.make(other) + (-self)

    def __mul__(self, other):
        z = C.make(other)
        return C(self.re*z.re-self.im*z.im, self.re*z.im+self.im*z.re)

    __rmul__ = __mul__


def wedge(a, b):
    result = {}
    for x, cx in a.items():
        for y, cy in b.items():
            if x & y:
                continue
            swaps = sum((y & ((1 << i)-1)).bit_count()
                        for i in range(x.bit_length()) if x & (1 << i))
            mask = x | y
            result[mask] = result.get(mask, F(0)) + (-1)**swaps * cx * cy
    return {k: v for k, v in result.items() if v}


def exterior_exp(q, variables):
    result, term = {0: F(1)}, {0: F(1)}
    for n in range(1, variables+1):
        term = {k: v/n for k, v in wedge(term, q).items()}
        if not term:
            break
        for k, v in term.items():
            result[k] = result.get(k, F(0)) + v
    return {k: v for k, v in result.items() if v}


def integrate_pair(poly):
    # Variable order xi1,xi2,eta1,eta2,chi1,chi2; integral xi1*xi2 = 1.
    return {k >> 2: v for k, v in poly.items() if k & 3 == 3}


def envelope(poly, radius):
    return max((radius**k.bit_count()*abs(v) for k, v in poly.items()), default=F(0))


def q_normalization_tests():
    rng = random.Random(120241)
    count = 0
    for coupling_mix in [F(0), F(1, 7), F(1, 2), F(1)]:
        q = [F(1, 3), F(2, 3)]
        pi = [[coupling_mix*(q[i] if i == j else 0)+(1-coupling_mix)*q[i]*q[j]
               for j in range(2)] for i in range(2)]
        for _ in range(24):
            a1, t1, t2, b1, b2 = [[F(rng.randrange(-7, 9), rng.randrange(1, 5))
                                   for _ in range(2)] for _ in range(5)]
            a2 = [F(rng.randrange(1, 8), 3) for _ in range(2)]
            m, zg, z = F(rng.randrange(-5, 6), 2592), F(5, 3), F(1, 10**9)
            scale = zg/z
            kd = w.corrected_wedge(q, pi, a1, a2, t1, t2)["corrected"]
            kb = w.corrected_wedge(q, pi, b1, b2, t1, t2)["corrected"]
            means = [w.expectation(q, v) for v in [a1, a2, t1, t2, b1, b2]]
            A1, A2, T1, T2, B1, B2 = means
            delta = (scale*A1)*(scale*T2)-(scale*A2)*(scale*T1)
            p = (scale*B1)*(scale*T2)-(scale*B2)*(scale*T1)+m*delta
            check(delta/(scale*A2)**2 == kd/A2**2, "vacuum factor did not cancel")
            check(p/(scale*A2)**2 == (kb+m*kd)/A2**2, "numerator normalization")
            keep = [[v[0], F(0)] for v in [a1, a2, t1, t2]]
            kr = w.corrected_wedge(q, pi, *keep)["corrected"]
            check(kr == w.expectation(q, keep[0])*w.expectation(q, keep[3])
                  - w.expectation(q, keep[1])*w.expectation(q, keep[2]), "retained covariance")
            count += 1
    # Hidden covariance and wrong marginal are different errors.
    q = [F(1, 2)]*2
    pi = [[F(1, 2), F(0)], [F(0), F(1, 2)]]
    out = w.corrected_wedge(q, pi, [1, -1], [0, 0], [0, 0], [1, -1])
    check(out["joint"] == 1 and out["corrected"] == 0, "covariance negative control")
    must_reject(w.corrected_pair, q, [[1, 0], [0, 0]], [1, 2], [3, 4])
    # Real part may be taken AFTER the full complex product, never per factor.
    zi = C(F(0), F(1))
    out = w.corrected_wedge(q, pi, [zi, zi], [C(1), C(1)],
                            [C(0), C(0)], [-zi, -zi])
    check(out["corrected"] == C(1), "bilinear complex covariance")
    check(zi.re * (-zi).re == 0, "real-part negative control")
    # Correct conversion with a retained Z_R, and wrong truncated current.
    z, zr, rawD, rawC2, rawC2R = F(7), F(3), F(5), F(2), F(1)
    check((rawD/zr**2)*(zr/z)**2/(rawC2/z)**2 == rawD/rawC2**2,
          "retained vacuum conversion")
    check(rawD/rawC2R**2 != rawD/rawC2**2, "truncated current must change answer")
    return {"random_exact_cases": count, "negative_controls": 4}


def sign_and_scale_tests():
    check(w.retained_margin(2, F(1, 4), 3, F(1, 10))["strict"], "retained margin")
    check(not w.retained_margin(1, 0, 10, F(1, 100))["strict"], "strict equality rejected")
    result = w.zero_set_margin(F(1, 4), F(1, 2), F(1, 100), F(1, 100))
    check(result["relative_test"] and not result["beats_error"] and result["lower"] == F(1, 200),
          "delta/W confused with delta/c2 squared")
    check(w.zero_set_margin(F(1, 4), F(1, 2), 1, F(1, 3))["beats_error"], "positive control")
    # Pointwise complete Hilbert columns do not certify a regular root by Gram positivity.
    for m in [F(-1), F(-1, 2), F(0), F(1, 2), F(1)]:
        x, y = [F(1), F(0), F(0)], [F(0), F(1), F(0)]
        b = [1-m, -m, F(1, 2)]
        e = [x[j]-b[j] for j in range(3)]
        dot = lambda u, v: sum(a*b for a, b in zip(u, v))
        check(-dot(b, y) == m and 1-dot(b, x) == m, "colliding zero")
        check(dot(e, e)*dot(b, b)-dot(e, b)**2 == m*m+F(1, 4), "strict Gram")
    # Root-only regularity is weaker than whole-interval regularity.
    check(1-4*F(1, 2)**2 == 0 and 1-4*F(0)**2 == 1, "off-root determinant zeros")
    # m^3/1 has a nondegenerate denominator but no transverse zero.
    check(F(-1)**3 < 0 < F(1)**3 and 3*F(0)**2 == 0, "transversality control")
    d = F(1, 2592)
    p = lambda beta, m: m+(beta-4)*d
    check(p(4, -d) < 0 < p(4, d), "bare-line bracket")
    check(p(6, -d) > 0 and p(6, d) > 0, "fixed-output chart counterexample")
    # R_N=1/N -> 0 does not pay physical N*R_N.
    check(all(n*F(1, n) == 1 for n in [36, 432, 10**6]), "original units")
    return {"groups": 8, "regular_root_does_not_mean_transverse": True}


def budgets(q, p, M):
    a = w.expectation(q, list(map(abs, p)))
    s = w.expectation(q, [y-abs(x) for x, y in zip(p, M)])
    b = 2*w.expectation(q, [max(-x, F(0)) for x in p])
    return a, s, b


def law_and_saturation_tests():
    d, r = F(1, 2592), F(1, 2)
    nu, mu = [F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]
    table = []
    for m in [-d, F(0), d]:
        ps, Ms = [F(1, 4), m], []
        for p in ps:
            # xi1 xi2, eta1 xi1, -eta2 xi2, in canonical order.
            poly = integrate_pair(exterior_exp({3: p, 5: F(-1), 10: F(1)}, 4))
            check(poly == {k: v for k, v in {0: p, 3: F(1)}.items() if v}, "full 2-variable source")
            check(poly[3] == 1, "saturation was lost")
            Ms.append(envelope(poly, r))
        check(Ms == [F(1, 4)]*2, "same-radius majorant")
        av, sv, bv = budgets(nu, ps, Ms)
        am, sm, bm = budgets(mu, ps, Ms)
        cv, cm = (av+sv)/(av-bv), (am+sm)/(am-bm)
        trans = w.density_transfer(av, sv, bv, F(1, 3), 3)
        check(cm <= trans["ratio_upper"], "density transfer failed")
        check(cm > cv, "naive reuse should fail")
        if m <= 0:
            check(cm == trans["ratio_upper"], "sharp two-point fixture")
        table.append({"m": m, "source_ratio_nu": cv, "source_ratio_mu": cm,
                      "valid_transfer_upper": trans["ratio_upper"]})
    count = 0
    for v in [F(1, 4), F(1, 2), F(3, 4)]:
        for u in [F(1, 4), F(1, 2), F(3, 4)]:
            nu, mu = [v, 1-v], [u, 1-u]
            h = [mu[i]/nu[i] for i in range(2)]
            for p0 in [F(1, 8), F(1, 4), F(1, 2)]:
                for p1 in [F(-1, 100), F(0), F(1, 100), F(1, 8)]:
                    ps = [p0, p1]
                    M = [max(abs(p), r*r) for p in ps]
                    a, s, b = budgets(nu, ps, M)
                    targetZ = w.expectation(mu, ps)
                    targetM = w.expectation(mu, M)
                    try:
                        bound = w.density_transfer(a, s, b, min(h), max(h))
                    except ValueError:
                        continue
                    check(targetZ > 0 and targetM/targetZ <= bound["ratio_upper"], "general transfer")
                    ep = w.expectation(nu, [abs(h[i]-1)*abs(ps[i]) for i in range(2)])
                    em = w.expectation(nu, [abs(h[i]-1)*M[i] for i in range(2)])
                    if a-b > ep:
                        check(targetM/targetZ <= w.weighted_transfer(a, s, b, ep, em), "weighted transfer")
                    count += 1
    # Changing integration reference on the SAME base law is valid.
    q, pc, nuc = [F(2, 5), F(3, 5)], [F(5), F(7)], [F(10, 31), F(21, 31)]
    for f in [[F(1, 4), F(0)], [F(1, 4), -d], [F(1, 4)]*2, [F(1)]*2]:
        check(w.expectation(nuc, [f[i]/pc[i] for i in range(2)]) == F(5, 31)*w.expectation(q, f),
              "compensated positive-reference conversion")
    # Terminal disintegration uses Z_c(v)-weighted outer measure.
    av, sv, outer = [F(1), F(1, 12)], [F(0), F(1, 12)], [F(1, 4), F(3, 4)]
    check((w.expectation(outer, av)+w.expectation(outer, sv))/w.expectation(outer, av) == F(6, 5),
          "terminal comparator weights")
    check((sum(av)+sum(sv))/sum(av) == F(14, 13), "unweighted terminal average control")
    return {"minimal_counterexample": table, "general_transfer_cases": count,
            "reference_conversion_cases": 4, "terminal_weight_negative_control": True}


def terminal_root_tests():
    d, r = F(1, 2592), F(1, 2)
    roots = [-d/4, -d/2]
    points = [-d, d, F(0)] + roots
    count = 0
    for m in points:
        for offset in [d/4, 3*d/4]:
            f = m+offset
            poly = integrate_pair(exterior_exp({3: F(1), 5: F(-1), 10: F(1), 48: f}, 6))
            wanted = {0: F(1), 3: F(1), 12: f, 15: f}
            check(poly == {k: v for k, v in wanted.items() if v}, "full contact polynomial")
            check(envelope(poly, r) == 1, "uniform terminal envelope")
            count += 1
    conditional, full = lambda m: m+d/4, lambda m: m+d/2
    check(conditional(roots[0]) == 0 and full(roots[0]) == d/4, "conditional root mismatch")
    check(full(roots[1]) == 0 and roots[0] != roots[1], "full root")
    check(F(7, 4)*d < 1, "whole-interval envelope proof constant")
    return {"full_exterior_polynomials": count, "conditional_root": roots[0],
            "integrated_root": roots[1], "residual_at_conditional_root": d/4}


def window_tests():
    cases = 0
    for ell in [F(1), F(10), F(100), F(400), F(1000)]:
        for a in [F(0), F(1, 1000), F(1, 10), F(3, 25), F(1, 5)]:
            for e in [F(0), F(1, 10**7), F(1, 1000)]:
                out = w.mass_window(a, a, 1, ell, e)
                mlo, mhi = -a/ell-e, -a/ell+e
                left = max(-F(1, 2592), -F(3, 25)/ell)
                included = mlo >= left and mhi <= F(1, 2592)
                excluded = mhi < left
                check((out["status"] == "contained") == included, "mass inclusion iff")
                check((out["status"] == "strictly_below") == excluded, "mass exclusion iff")
                cases += 1
    check(w.mass_window(F(3, 25), F(3, 25), 1, 400, 0)["status"] == "contained", "closed boundary")
    check(w.mass_window(F(3, 25), F(3, 25), 1, 400, F(1, 10**8))["status"] == "enclosure_does_not_decide",
          "boundary remainder")
    # Actual N=432 original sign-certificate mass, membership only (not inertia replay).
    n, t = 432, F(9820671690445, 10**17)
    lo, hi = w.log_bounds(n)
    check(n % 9 == 0 and F(6) < lo < hi < 7, "geometry/log interval")
    check(t < F(1, 5184) < F(1, 2592) and t*hi < F(3, 25), "actual sign field in J_N")
    # Independent series decomposition identity at powers of two.
    l2, u2 = w.log_bounds(2)
    l512, u512 = w.log_bounds(512)
    check(l512 == 9*l2 and u512 == 9*u2, "exact logarithm decomposition")
    check(w.certified_mass_window(432, F(1, 10000), F(1, 10000), 1, 0)["status"] == "contained",
          "certified-log inclusion fixture")
    check(w.certified_mass_window(432, 1, 1, 1, 0)["status"] == "strictly_below",
          "certified-log exclusion fixture")
    # Arithmetic of the stiffness corollary; illustrative parameters only,
    # not an evaluated physical alpha or selected October stiffness.
    c, eta, ell = F(3, 25), F(1, 100), F(400)
    a, e = c+2*eta, eta/ell
    check((a+eta)/ell <= F(1, 2592), "stiffness corollary bare cap")
    check(-a/ell+e < -c/ell and -a/ell-e >= -F(1, 2592), "stiffness corollary exclusion")
    return {"exact_interval_cases": cases, "N432_mass_inside_J_N": True,
            "N432_mass": -t, "inertia_recomputed": False}


def input_hygiene_tests():
    must_reject(w.rational, 0.1)
    must_reject(w.rational, True)
    must_reject(w.probability, [F(1, 2), F(1, 3)])
    must_reject(w.source_budget, 1, 0, 1)
    must_reject(w.density_transfer, 1, 0, 2, F(1, 2), 2)
    must_reject(w.zero_set_margin, F(-1), F(1, 2), 1)
    must_reject(w.weighted_transfer, 1, 0, 0, 1, 1)
    actual = HERE / "actual_inputs.json"
    result = w.check_actual(actual)
    check(result["status"] == "REJECT_INTAKE" and not result["scientific_acceptance"],
          "five actual PRs must not create a physical witness")
    fields = {x["field"] for x in result["reasons"]}
    check({"base_law", "conditioning", "coupling_path", "source_dictionary", "root_condition"} <= fields,
          "missing domain distinctions")
    # Deliberately different reference names cause no extra mismatch by themselves.
    check("positive_reference" not in fields, "reference changes wrongly treated as law changes")
    return {"malformed_input_controls": 7, "actual_intake_rejected": True,
            "actual_rejection_reasons": len(result["reasons"])}


def candidate_tests():
    data = json.loads((HERE / "finite_candidate.json").read_text())
    result = w.check_candidate(data)
    check(result["status"] == "PASS_CONDITIONAL_INTAKE" and
          result["source_ratio_upper"] == F(4, 3) and
          result["abs_delta_over_c2_squared_lower"] == 1 and
          not result["scientific_acceptance"], "finite joint intake")
    # Recompute its numbers from the actual declared finite algebra.
    q, p = [F(3, 4), F(1, 4)], [F(1, 4), F(0)]
    pi = [[q[0], F(0)], [F(0), q[1]]]
    det = w.corrected_wedge(q, pi, [F(0)]*2, p, [-x for x in p], [F(0)]*2)
    check(det["joint"] == F(3, 64) and abs(det["cov21"]-det["cov12"]) == F(3, 256),
          "candidate covariance numbers")
    a2 = w.expectation(q, p)
    check(a2 == F(3, 16) and det["corrected"]/a2**2 == 1, "candidate current")
    # The independent rho route needs no retained covariance certificate.
    alternate = copy.deepcopy(data)
    alternate["denominator"] = {
        "domain": copy.deepcopy(data["domain"]), "coverage": "all_P_zeros",
        "mode": "rho_on_P_zeros", "ratio": "delta/W", "anchor": "W/c2^2",
        "rho_upper": "0", "kappa": "1", "anchor_lower": "1", "error": "0"}
    check(w.check_candidate(alternate)["abs_delta_over_c2_squared_lower"] == 1,
          "alternative denominator route")
    controls = 0
    for role, field, bad in [
        ("sources", "base_law", "different_base_law"),
        ("sources", "conditioning", "identity_terminal"),
        ("sources", "source_dictionary", "saturation_deleted"),
        ("sources", "radius", "1/4"),
        ("endpoints", "coupling_path", "different_output_graph"),
        ("denominator", "mass_units", "N_times_m"),
        ("denominator", "coupling_units", "beta=1/g^2"),
        ("denominator", "fermion_content", "extra_Majorana_copy"),
        ("denominator", "pfaffian_orientation", "opposite_orientation"),
        ("denominator", "spatial_boundary", "changed_spatial_seam"),
        ("sources", "history_parameters", "changed_noise_stiffness"),
        ("denominator", "temporal_boundary", "periodic_fermions"),
        ("sources", "root_condition", "conditional_scalar_F=0")]:
        bad_data = copy.deepcopy(data)
        bad_data[role]["domain"][field] = bad
        must_reject(w.check_candidate, bad_data)
        controls += 1
    no_continuity = copy.deepcopy(data)
    del no_continuity["hypotheses"]["continuous_original_numerator"]
    must_reject(w.check_candidate, no_continuity)
    controls += 1
    empty = copy.deepcopy(data)
    empty["domain"]["base_law"] = ""
    must_reject(w.check_candidate, empty)
    controls += 1
    placeholder = copy.deepcopy(data)
    for part in [placeholder] + [placeholder[x] for x in ("endpoints", "denominator", "sources")]:
        part["domain"]["base_law"] = "unknown"
    must_reject(w.check_candidate, placeholder)
    controls += 1
    placeholder = copy.deepcopy(data)
    placeholder["hypotheses"]["continuous_original_numerator"] = "unknown"
    must_reject(w.check_candidate, placeholder)
    controls += 1
    for role, field, bad in [
        ("sources", "coverage", "one_unmatched_scalar_root"),
        ("denominator", "current", "truncated_E_q_a2"),
        ("denominator", "ratio", "delta/W"),
        ("denominator", "error", "1"),
        ("sources", "b_upper", "3/16"),
        ("endpoints", "left", ["0", "1"])]:
        bad_data = copy.deepcopy(data)
        bad_data[role][field] = bad
        must_reject(w.check_candidate, bad_data)
        controls += 1
    return {"positive_routes": 2, "finite_numbers_recomputed": True,
            "same_witness_negative_controls": controls}


def main():
    result = {"scope": "exact finite auxiliary arithmetic plus source-domain audit",
              "physical_Wilson_integration": False, "GPU": False,
              "q_normalization": q_normalization_tests(),
              "sign_and_scale": sign_and_scale_tests(),
              "law_and_saturation": law_and_saturation_tests(),
              "conditional_terminal_root": terminal_root_tests(),
              "mass_window": window_tests(),
              "input_hygiene": input_hygiene_tests(),
              "same_witness_candidate": candidate_tests(), "status": "PASS"}
    print(json.dumps(w.jsonable(result), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
