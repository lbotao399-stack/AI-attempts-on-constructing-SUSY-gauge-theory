#!/usr/bin/env python3
"""P12: exact arithmetic for the *conditional* same-witness intake.

This program does not prove a physical input estimate from a JSON declaration.
No successful exit grants B08/C14 credit. All arithmetic is rational; source
provenance and the scope of the actual five PRs are checked separately.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re
import subprocess


def rational(x):
    if isinstance(x, bool) or isinstance(x, float):
        raise ValueError("use an exact integer or rational string, not bool/float")
    if isinstance(x, (str, int, F)):
        return F(x)
    raise ValueError("missing or non-rational bound")


def probability(weights):
    w = tuple(map(rational, weights))
    if not w or any(x < 0 for x in w) or sum(w) != 1:
        raise ValueError("weights must be a nonnegative probability")
    return w


def expectation(weights, values):
    if len(weights) != len(values):
        raise ValueError("different vector lengths")
    return sum((p * v for p, v in zip(weights, values)), F(0))


def corrected_pair(weights, coupling, x, y):
    """Bilinear covariance; x,y may also be exact complex-rational objects."""
    w = probability(weights)
    n = len(w)
    pi = tuple(tuple(map(rational, row)) for row in coupling)
    if len(pi) != n or any(len(row) != n for row in pi):
        raise ValueError("wrong coupling shape")
    if any(z < 0 for row in pi for z in row):
        raise ValueError("negative coupling mass")
    if any(sum(pi[i]) != w[i] for i in range(n)):
        raise ValueError("first marginal is not the declared gauge law")
    if any(sum(pi[i][j] for i in range(n)) != w[j] for j in range(n)):
        raise ValueError("second marginal is not the declared gauge law")
    if len(x) != n or len(y) != n:
        raise ValueError("wrong observable shape")
    joint = sum((pi[i][j] * x[i] * y[j]
                 for i in range(n) for j in range(n)), F(0))
    cov = joint - expectation(w, x) * expectation(w, y)
    return joint, cov, joint - cov


def corrected_wedge(weights, coupling, x1, x2, y1, y2):
    j12, c12, _ = corrected_pair(weights, coupling, x1, y2)
    j21, c21, _ = corrected_pair(weights, coupling, x2, y1)
    return {"joint": j12 - j21, "cov12": c12, "cov21": c21,
            "corrected": j12 - j21 - c12 + c21}


def retained_margin(magnitude_lower, covariance_upper, a2_upper, error):
    """#245 -> #223 in q units, using the UNTRUNCATED E_q a2."""
    m, c, u, e = map(rational, (magnitude_lower, covariance_upper, a2_upper, error))
    if min(m, c, e) < 0 or u <= 0:
        raise ValueError("invalid nonnegative bounds / current upper bound")
    gap = m - c - e * u * u
    return {"strict": gap > 0, "raw_gap": gap,
            "relative_lower": max(F(0), (m-c)/(u*u)-e)}


def zero_set_margin(rho_upper, kappa, w_over_c2_squared_lower, error=0):
    """Square test avoids rounding sqrt(rho); W/c2^2 cannot be omitted."""
    rho, k, w, e = map(rational, (rho_upper, kappa, w_over_c2_squared_lower, error))
    if rho < 0 or not 0 < k <= 1 or w <= 0 or e < 0:
        raise ValueError("invalid zero-set relative-margin inputs")
    relative_ok = rho <= (1-k)**2
    return {"relative_test": relative_ok, "lower": k*w,
            "beats_error": relative_ok and k*w > e}


def source_budget(a_lower, s_upper, b_upper):
    a, s, b = map(rational, (a_lower, s_upper, b_upper))
    if min(a, s, b) < 0 or a <= b:
        raise ValueError("a > b >= 0 and s >= 0 are required")
    return 1 + (s+b)/(a-b)


def density_transfer(a_lower, s_upper, b_upper, density_lower, density_upper):
    """Changed BASE law, same p,p_c,M_r; normalized comparator RN bounds.

    Splitting positive/negative Pfaffians improves l*a-u*b to
    l*a-(l+u)*b/2. Legitimate compensated reference changes need no such loss.
    """
    a, s, b, lo, hi = map(rational, (a_lower, s_upper, b_upper,
                                   density_lower, density_upper))
    if min(a, s, b) < 0 or not 0 < lo <= 1 <= hi:
        raise ValueError("invalid source/density bounds")
    d = lo*a - (lo+hi)*b/2
    if d <= 0:
        raise ValueError("no positive target denominator certified")
    return {"denominator_lower": d, "ratio_upper": 1+hi*(s+b)/d}


def weighted_transfer(a, s, b, delta_p, delta_M):
    a, s, b, ep, em = map(rational, (a, s, b, delta_p, delta_M))
    if min(a, s, b, ep, em) < 0 or a-b <= ep:
        raise ValueError("weighted denominator error exhausts the margin")
    return (a+s+em)/(a-b-ep)


def mass_window(alpha_lower, alpha_upper, K, logN, error):
    """Exact supplied logN value (or a symbolic test value), not a log oracle.

    For a real N use certified log endpoints externally. The analytic result
    in PROOF.md is valid for the exact ell=log N. This function never turns a
    floating log into a certificate.
    """
    al, ah, k, ell, e = map(rational, (alpha_lower, alpha_upper, K, logN, error))
    if not 0 <= al <= ah or k <= 0 or ell <= 0 or e < 0:
        raise ValueError("invalid mass enclosure")
    h = min(ell/F(2592), F(3, 25))
    if ah*k+e*ell <= h:
        status = "contained"
    elif al*k-e*ell > h:
        status = "strictly_below"
    else:
        status = "enclosure_does_not_decide"
    return {"status": status, "scaled_window_lower": -h,
            "scaled_mass_enclosure": [-ah*k-e*ell, -al*k+e*ell]}


def log_bounds(n, terms=40):
    """Rational bounds for log(integer n), from the positive atanh series."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 1 or terms < 1:
        raise ValueError("n and terms must be positive integers")
    power = n.bit_length()-1

    def series(t):
        low = 2*sum((t**(2*j+1)/F(2*j+1) for j in range(terms)), F(0))
        tail = 2*t**(2*terms+1)/(F(2*terms+1)*(1-t*t))
        return low, low+tail

    l2, u2 = series(F(1, 3))
    x = F(n, 2**power)
    lx, ux = series((x-1)/(x+1))
    return power*l2+lx, power*u2+ux


def certified_mass_window(n, alpha_lower, alpha_upper, K, error):
    al, ah, k, e = map(rational, (alpha_lower, alpha_upper, K, error))
    if not 0 <= al <= ah or k <= 0 or e < 0:
        raise ValueError("invalid mass bounds")
    lo, hi = log_bounds(n)
    if lo <= 0:
        raise ValueError("N must exceed 1")
    d, c = F(1, 2592), F(3, 25)
    inclusion = ah*k <= min((d-e)*lo, (d-e)*hi) and ah*k+e*hi <= c
    exclusion = al*k-e*hi > min(d*hi, c)
    return {"status": "contained" if inclusion else
            "strictly_below" if exclusion else "enclosure_does_not_decide",
            "log_width": hi-lo}


def domain_fingerprint(domain):
    # Identity of declarations only, not a theorem that two physical laws agree.
    return hashlib.sha256(json.dumps(domain, sort_keys=True, separators=(",", ":"))
                          .encode()).hexdigest()


def check_actual(path):
    """Reject incomplete physical intake; never award scientific acceptance."""
    data = json.loads(Path(path).read_text())
    by_role = {}
    target = data["target"]
    for role, supply in data["suppliers"].items():
        reasons = []
        for key in ("base_law", "conditioning", "coupling_path", "coupling_units", "mass_units",
                    "temporal_boundary", "spatial_boundary", "fermion_content",
                    "pfaffian_orientation", "history_parameters", "source_dictionary", "root_condition"):
            if supply["domain"].get(key) != target.get(key):
                reasons.append({"role": role, "field": key,
                                "problem": "identity_or_comparison_required"})
        # Reference names are intentionally not compared: q and nu_c can be
        # exact compensated representations of ONE base law.
        for key in supply["required_bounds"]:
            if supply["bounds"].get(key) is None:
                reasons.append({"role": role, "field": key,
                                "problem": "actual_bound_not_supplied"})
        by_role[role] = reasons
    # The corrected covariance route and the current-relative route are
    # alternatives. Neither should become an artificial prerequisite of the other.
    groups = [("fixed_output_graph",), ("signed_endpoints",),
              ("same_radius_source_budget",),
              ("zero_set_regular_denominator", "retained_determinant_certificate")]
    reasons = [reason for group in groups if all(by_role[role] for role in group)
               for role in group for reason in by_role[role]]
    return {"status": "REJECT_INTAKE" if reasons else "DECLARATIONS_CONSISTENT",
            "scientific_acceptance": False,
            "physical_estimates_computed": False,
            "input_prs": data["input_prs"], "reasons": reasons}


def check_candidate(data):
    """Validate declarations AND sufficient inequalities, never their physics.

    A supplier's coverage over all candidate zeros is a theorem input, not a
    fact established by sampling. Different source/radius/base-law declarations
    require a separately proved conversion before using this narrow intake.
    """
    if data.get("scope") not in ("finite_auxiliary", "conditional_inputs"):
        raise ValueError("declare finite_auxiliary or conditional_inputs scope")
    domain = data["domain"]
    required = ("geometry", "base_law", "conditioning", "coupling_path", "coupling_units", "mass_units",
                "temporal_boundary", "spatial_boundary", "fermion_content", "pfaffian_orientation",
                "history_parameters",
                "source_dictionary", "radius", "field_units",
                "root_condition", "contacts", "mass_interval")
    if any(domain.get(key) is None for key in required):
        raise ValueError("incomplete common witness declaration")
    placeholders = {"unknown", "unspecified", "missing", "tbd", "todo", "?", "null", "not supplied"}
    for key in required:
        if key not in ("mass_interval", "radius") and (
                not isinstance(domain[key], str) or not domain[key].strip() or
                domain[key].strip().casefold() in placeholders):
            raise ValueError("empty/non-text witness identifier: " + key)
    for key in ("continuous_original_numerator", "positive_original_current",
                "positive_comparator", "same_law_complete_source_representation"):
        citation = data.get("hypotheses", {}).get(key)
        if (not isinstance(citation, str) or not citation.strip() or
                citation.strip().casefold() in placeholders | {"none"}):
            raise ValueError("missing explicit theorem input: " + key)
    if domain["contacts"] != "complete":
        raise ValueError("source/contact dictionary incomplete")
    radius = rational(domain["radius"])
    if radius <= 0:
        raise ValueError("source radius must be positive")

    def interval(x):
        if not isinstance(x, list) or len(x) != 2:
            raise ValueError("expected two exact interval endpoints")
        lo, hi = map(rational, x)
        if lo > hi:
            raise ValueError("reversed interval")
        return lo, hi

    ilo, ihi = interval(domain["mass_interval"])
    if ilo == ihi:
        raise ValueError("a singleton does not give an endpoint bracket")
    for role in ("endpoints", "denominator", "sources"):
        supplier = data[role]
        if domain_fingerprint(supplier["domain"]) != domain_fingerprint(domain):
            raise ValueError(role + ": different witness; explicit conversion required")
        if role != "endpoints" and supplier.get("coverage") not in ("all_P_zeros", "entire_interval"):
            raise ValueError(role + ": a different or sampled root set is insufficient")
    ep = data["endpoints"]
    if ep.get("quantity") not in ("raw_original_P", "P/c2^2"):
        raise ValueError("wrong signed numerator normalization")
    left, right = interval(ep["left"]), interval(ep["right"])
    if not (left[1] < 0 < right[0] or right[1] < 0 < left[0]):
        raise ValueError("no strict signed endpoint bracket")

    det = data["denominator"]
    if det["mode"] == "rho_on_P_zeros":
        if det.get("ratio") != "delta/W" or det.get("anchor") != "W/c2^2":
            raise ValueError("relative determinant and anchor have incompatible units")
        out = zero_set_margin(det["rho_upper"], det["kappa"], det["anchor_lower"], det["error"])
        if not out["beats_error"]:
            raise ValueError("zero-set margin does not exceed the error")
        margin = out["lower"]-rational(det["error"])
    elif det["mode"] == "corrected_retained":
        if det.get("ratio") != "delta/c2^2" or det.get("current") != "untruncated_E_q_a2":
            raise ValueError("wrong retained determinant normalization/current")
        out = retained_margin(det["joint_magnitude_lower"], det["both_covariances_upper"],
                              det["a2_upper"], det["error"])
        if not out["strict"]:
            raise ValueError("corrected retained margin does not exceed error")
        margin = out["relative_lower"]
    else:
        raise ValueError("unknown determinant route")
    src = data["sources"]
    if src.get("quantity") != "same_radius_full_coefficient_majorant_over_original_Z":
        raise ValueError("wrong C14 source quantity")
    bound = source_budget(src["a_lower"], src["s_upper"], src["b_upper"])
    return {"status": "PASS_CONDITIONAL_INTAKE", "scope": data["scope"],
            "domain_fingerprint": domain_fingerprint(domain),
            "abs_delta_over_c2_squared_lower": margin, "source_ratio_upper": bound,
            "scientific_acceptance": False, "transversality_or_uniqueness": False,
            "physical_estimates_computed": False}


def source_check(repo, manifest):
    data = json.loads(Path(manifest).read_text())
    checked = []
    for item in data["files"]:
        if not re.fullmatch(r"[0-9a-f]{40}", item["commit"]):
            raise ValueError("source commit is not a full immutable SHA")
        spec = item["commit"] + ":" + item["path"]
        raw = subprocess.check_output(["git", "-C", str(repo), "show", spec])
        blob = subprocess.check_output(["git", "-C", str(repo), "rev-parse", spec],
                                       text=True).strip()
        digest = hashlib.sha256(raw).hexdigest()
        if blob != item["git_blob"] or digest != item["sha256"]:
            raise ValueError("source mismatch: " + spec)
        checked.append(item["id"])
    return {"status": "PASS_SOURCE_BYTES", "files": len(checked),
            "ids": checked, "mathematical_acceptance": False}


def jsonable(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, dict):
        return {k: jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [jsonable(v) for v in x]
    return x


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--actual", type=Path)
    p.add_argument("--candidate", type=Path)
    p.add_argument("--source-check", type=Path, metavar="REPOSITORY")
    p.add_argument("--manifest", type=Path, default=Path(__file__).with_name("sources.json"))
    args = p.parse_args()
    if args.actual:
        result = check_actual(args.actual)
        print(json.dumps(result, indent=2))
        return 2 if result["reasons"] else 0
    if args.candidate:
        result = check_candidate(json.loads(args.candidate.read_text()))
        print(json.dumps(jsonable(result), indent=2))
        return 0
    if args.source_check:
        print(json.dumps(source_check(args.source_check, args.manifest), indent=2))
        return 0
    p.error("choose --actual, --candidate or --source-check")


if __name__ == "__main__":
    raise SystemExit(main())
