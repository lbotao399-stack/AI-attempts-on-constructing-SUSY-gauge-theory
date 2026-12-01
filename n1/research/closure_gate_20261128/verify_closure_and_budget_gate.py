#!/usr/bin/env python3
"""Zero-float verifier and numerical budget-gate validator for Issue #180.

Uses exact rational arithmetic (fractions.Fraction) and Python standard library only.
Executes:
1. Source-registry Git blob verification against repository history.
2. NC1-CrossFeedback: Exact rational verification that decoupled forward/backward
   contractions (1/2 < 1 and 3/4 < 1) fail to contract when coupled with cross-feedback
   (spectral radius > 1 in exact rational polynomial check).
3. Exact three-part adjacent-cutoff telescoping identity (TC-3) and signed-denominator
   ratio decomposition on rational fixtures, plus NC2-NearZeroDenominator proving that
   exponentially small unnormalized differences |N_{k+1}-N_k|, |Z_{k+1}-Z_k| <= 3^{-k}
   diverge when |Z_k| = 4^{-k} lacks a uniform positive floor c_p > 0.
4. Budget-gate JSON validator (--check-budget) enforcing all 7 fields of Issue #180
   Item 3-4, verified on budget_gate_example.json and 4 negative-control invalid receipts
   (NC3a diagnostic claiming closure, NC3b uncovered domain exceeding margin, NC3c
   fixed-N certificate claiming cutoff-uniform continuum progress, NC3d non-diagnostic
   packet with zero denominator_lower_bound).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from math import prod
import subprocess
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob_file(path: Path) -> str:
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def parse_nonneg_rational(val: object, field: str) -> Fraction:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{field} must be a non-empty rational string")
    q = Fraction(val)
    if q < 0:
        raise ValueError(f"{field} must be >= 0, got {q}")
    return q


def validate_budget_receipt(rec: dict) -> dict:
    required_str = [
        "schema_version",
        "target_inequality_id",
        "integration_domain",
        "external_field_class",
        "common_units",
        "entailed_conclusion",
        "stopping_criterion",
    ]
    for k in required_str:
        if not isinstance(rec.get(k), str) or not rec[k].strip():
            raise ValueError(f"Missing or empty required string field: {k}")
    if not isinstance(rec.get("issue_id"), int) or rec["issue_id"] <= 0:
        raise ValueError("issue_id must be a positive integer")
    for bfield in ("diagnostic_only", "claims_threshold_closure", "claims_cutoff_uniform_continuum_progress"):
        if type(rec.get(bfield)) is not bool:
            raise ValueError(f"{bfield} must be boolean")

    denom_floor = parse_nonneg_rational(rec.get("denominator_lower_bound"), "denominator_lower_bound")
    _ = Fraction(rec["target_threshold"])
    proved_margin = parse_nonneg_rational(rec.get("proved_margin"), "proved_margin")

    err = rec.get("error_ledger")
    if not isinstance(err, dict):
        raise ValueError("error_ledger must be an object")
    channels = ("rounding_error", "truncation_error", "uncovered_domain_error", "scale_mismatch_error")
    errs = {ch: parse_nonneg_rational(err.get(ch), f"error_ledger.{ch}") for ch in channels}
    total_err = sum(errs.values(), Fraction(0))

    if not rec["diagnostic_only"] and denom_floor <= 0:
        raise ValueError("Non-diagnostic receipt requires strictly positive denominator_lower_bound > 0")

    if rec["diagnostic_only"] and (rec["claims_threshold_closure"] or rec["claims_cutoff_uniform_continuum_progress"]):
        raise ValueError("diagnostic_only receipt cannot claim threshold closure or continuum progress")

    if rec["claims_threshold_closure"]:
        if denom_floor <= 0:
            raise ValueError("claims_threshold_closure requires strictly positive denominator_lower_bound")
        if proved_margin <= total_err:
            raise ValueError(f"Insufficient margin: proved_margin ({proved_margin}) <= total_error ({total_err})")

    if rec["claims_cutoff_uniform_continuum_progress"]:
        combined_scope = " ".join(
            rec[k].lower() for k in ("integration_domain", "external_field_class", "common_units")
        )
        if errs["uncovered_domain_error"] > 0 or errs["scale_mismatch_error"] > 0 or "fixed period" in combined_scope:
            raise ValueError(
                "Fixed-period, nonzero uncovered-domain, or nonzero scale-mismatch packet cannot claim cutoff-uniform continuum progress"
            )

    safety_ratio = str(proved_margin / total_err) if total_err > 0 else "infinity"
    dom_uncontrolled = errs["uncovered_domain_error"] + errs["scale_mismatch_error"]
    num_refinable = errs["rounding_error"] + errs["truncation_error"]
    halt_refinement = (rec["claims_threshold_closure"] and proved_margin > 2 * total_err) or (dom_uncontrolled > num_refinable)

    return {
        "valid": True,
        "total_uncontrolled_error": str(total_err),
        "safety_ratio_margin_over_error": safety_ratio,
        "recommend_halt_precision_refinement": halt_refinement,
    }


def check_sources() -> int:
    reg = json.loads((HERE / "source_registry.json").read_text(encoding="utf-8"))
    for src in reg["sources"]:
        spec = f"{src['commit']}:{src['path']}"
        blob = subprocess.check_output(["git", "rev-parse", spec], cwd=REPO_ROOT, text=True).strip()
        assert blob == src["git_blob"], f"Mismatch for {spec}: {blob} != {src['git_blob']}"
    return len(reg["sources"])


def check_nc1_cross_feedback() -> dict:
    # 1. Single-step Picard operator T = [[0, -1/2 * c12], [c21, 3/4]]:
    #    Decoupled contractions have |d nu / d nu_target| = 1/2 < 1 and |d K_next / d K| = 3/4 < 1,
    #    yet at c12 = -1, c21 = 1 (-c12*c21 = 1 >= 1/2), T = [[0, 1/2], [1, 3/4]] has P(lambda) = lambda^2 - 3/4 lambda - 1/2,
    #    with P(1) = -1/4 < 0 < P(5/4) = +1/8, certifying real dominant eigenvalue (3 + sqrt(41))/8 in (1, 5/4)!
    T = [[Fraction(0), Fraction(1, 2)], [Fraction(1), Fraction(3, 4)]]
    v = [Fraction(1), Fraction(1)]
    for _ in range(8):
        v = [T[0][0] * v[0] + T[0][1] * v[1], T[1][0] * v[0] + T[1][1] * v[1]]
    assert v[0] > 2 and v[1] > 4
    p_at_1 = Fraction(1) - Fraction(3, 4) - Fraction(1, 2)
    p_at_5_4 = Fraction(25, 16) - Fraction(15, 16) - Fraction(1, 2)
    assert p_at_1 == Fraction(-1, 4) < 0 and p_at_5_4 == Fraction(1, 8) > 0

    # 2. Multistep positive-majorant matrix T_plus = [[1/2, 1/2*|c12|], [|c21|, 3/4]]:
    #    det(I - T_plus) = (1 - 1/2)*(1 - 3/4) - (1/2)*|c12*c21| = 1/8 - (1/2)*|c12*c21|,
    #    which fails small-gain positivity whenever |c12*c21| >= 1/4 (e.g. at c12 = c21 = 1, det(I - T_plus) = -3/8 < 0)!
    det_I_minus_T_plus_at_quarter = (Fraction(1) - Fraction(1, 2)) * (Fraction(1) - Fraction(3, 4)) - Fraction(1, 2) * Fraction(1, 4)
    det_I_minus_T_plus_at_one = (Fraction(1) - Fraction(1, 2)) * (Fraction(1) - Fraction(3, 4)) - Fraction(1, 2) * Fraction(1)
    assert det_I_minus_T_plus_at_quarter == 0 and det_I_minus_T_plus_at_one == Fraction(-3, 8) < 0

    return {
        "picard_matrix_diagonal_contractions": ["1/2", "3/4"],
        "coupled_eigenvalue_interval_at_c12_neg1_c21_pos1": ["1", "5/4"],
        "eighth_iterate_from_1_1": [str(v[0]), str(v[1])],
        "positive_majorant_threshold_abs_c12_c21": "1/4",
        "det_I_minus_T_plus_at_unit_couplings": str(det_I_minus_T_plus_at_one),
    }


def check_two_cutoff_telescoping_and_nc2() -> dict:
    # Verify exact three-step telescoping S(theta', B', c12', J') - S(theta, B, c12, J) == d_tune + d_bulk + d_src
    # and exact 5-term connected-ratio identity (TC-4) proving O(c_p^-3) denominator sensitivity in d_tune / d_bulk
    # vs O(c_p^-2) in d_src (where Z' == Z)!
    def S_eval(
        theta: Fraction, bulk: Fraction, c12_vac: Fraction, src1: Fraction, src2: Fraction, src12: Fraction
    ) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
        Z = Fraction(2) + Fraction(1, 3) * theta + bulk
        N1 = src1 * (Fraction(1) + theta + Fraction(1, 2) * bulk)
        N2 = src2 * (Fraction(1) - Fraction(1, 2) * theta + bulk)
        N12 = src12 * (Fraction(2) + theta + bulk) + Fraction(1, 5) * src1 * src2 * Z
        S_conn = c12_vac + N12 / Z - (N1 / Z) * (N2 / Z)
        return Z, N1, N2, N12, S_conn

    w_N = (Fraction(1, 27), Fraction(1, 18), Fraction(1, 100), Fraction(3, 5), Fraction(2, 7), Fraction(1, 11))
    w_N1 = (Fraction(1, 81), Fraction(1, 54), Fraction(1, 300), Fraction(19, 30), Fraction(5, 14), Fraction(3, 22))

    Z_N, N1_N, N2_N, N12_N, S_N = S_eval(*w_N)
    Z_N1, N1_N1, N2_N1, N12_N1, S_N1 = S_eval(*w_N1)
    Z_t, N1_t, N2_t, N12_t, S_after_tune = S_eval(w_N[0], w_N1[1], w_N1[2], w_N1[3], w_N1[4], w_N1[5])
    Z_b, N1_b, N2_b, N12_b, S_after_bulk = S_eval(w_N[0], w_N[1], w_N1[2], w_N1[3], w_N1[4], w_N1[5])
    assert Z_b == Z_N  # In d_src, Z' == Z holds identically!

    d_tune = S_N1 - S_after_tune
    d_bulk = S_after_tune - S_after_bulk
    d_src = S_after_bulk - S_N
    assert d_tune + d_bulk + d_src == S_N1 - S_N

    # Verify exact 5-term connected-ratio identity (TC-4) on (Z_N1, N1_N1, N2_N1, N12_N1) vs (Z_N, N1_N, N2_N, N12_N):
    def connected_diff_5term(
        Zp: Fraction, N1p: Fraction, N2p: Fraction, N12p: Fraction,
        Z0: Fraction, N10: Fraction, N20: Fraction, N120: Fraction,
    ) -> Fraction:
        return (
            (N12p - N120) / Zp
            - (N120 / Z0) * (Zp - Z0) / Zp
            - ((N1p - N10) * N2p) / (Zp * Zp)
            - (N10 * (N2p - N20)) / (Z0 * Zp)
            + (N10 * N2p / (Z0 * Zp * Zp) + N10 * N20 / (Z0 * Z0 * Zp)) * (Zp - Z0)
        )

    lhs_core = (N12_N1 / Z_N1 - (N1_N1 / Z_N1) * (N2_N1 / Z_N1)) - (N12_N / Z_N - (N1_N / Z_N) * (N2_N / Z_N))
    assert lhs_core == connected_diff_5term(Z_N1, N1_N1, N2_N1, N12_N1, Z_N, N1_N, N2_N, N12_N)

    # Witness of exact O(c_p^-3) scaling when Z' != Z (N12=N12'=0, N1=N1'=N2=N2'=1, Z=c_p, Z'=c_p+eps):
    cp = Fraction(1, 10)
    eps = Fraction(1, 1000)
    cubic_witness = connected_diff_5term(cp + eps, Fraction(1), Fraction(1), Fraction(0), cp, Fraction(1), Fraction(1), Fraction(0))
    exact_cubic_coeff = Fraction(1) / (cp * (cp + eps) ** 2) + Fraction(1) / (cp * cp * (cp + eps))
    assert cubic_witness == exact_cubic_coeff * eps
    assert Fraction(1900) < cubic_witness / eps < Fraction(2000)  # ~ 2 / c_p^3 = 2000

    # Verify exact single-ratio identity A'/Z' - A/Z = (A'-A)/Z' - (A/Z)*(Z'-Z)/Z'
    A_p, Z_p, A_0, Z_0 = Fraction(17, 19), Z_N1, Fraction(13, 17), Z_N
    lhs = A_p / Z_p - A_0 / Z_0
    rhs = (A_p - A_0) / Z_p - (A_0 / Z_0) * (Z_p - Z_0) / Z_p
    assert lhs == rhs

    # Verify endpoint-frozen linear functional L_{R_N, R_{N+1}}(dZ, dN1, dN2, dN12) (TC-3)-(TC-4):
    # 1. Signed hybrid-zero witness (w0=(1,-1), w1=(2,-1), r0=(2,1), r1=(1,1)): physical endpoints = 1, hybrid = 0!
    w0, w1 = (Fraction(1), Fraction(-1)), (Fraction(2), Fraction(-1))
    r0, r1 = (Fraction(2), Fraction(1)), (Fraction(1), Fraction(1))
    assert sum(u * v for u, v in zip(w0, r0)) == 1 and sum(u * v for u, v in zip(w1, r1)) == 1
    assert sum(u * v for u, v in zip(w0, r1)) == 0

    # 2. Endpoint-frozen linear functional telescopes raw increments identically across 16 cases EVEN through Z_hyb = 0!
    def endpoint_linear_func(R0: tuple[Fraction, ...], R1: tuple[Fraction, ...], dR: tuple[Fraction, ...]) -> Fraction:
        z, n1, n2, n12 = R0
        Z, N1, N2, N12 = R1
        dZ, dN1, dN2, dN12 = dR
        return (
            dN12 / Z
            - (N2 / (Z * Z)) * dN1
            - (n1 / (z * Z)) * dN2
            + (-n12 / (z * Z) + (n1 * N2) / (z * Z * Z) + (n1 * n2) / (z * z * Z)) * dZ
        )

    zero_hybrid_cases = 0
    for z_end, Z_end in itertools.product((Fraction(-2), Fraction(1, 2), Fraction(1), Fraction(2)), repeat=2):
        R_end0 = (z_end, Fraction(-3), Fraction(2), Fraction(7))
        R_end1 = (Z_end, Fraction(1), Fraction(5), Fraction(-2))
        R_sharp = (Fraction(0), Fraction(0), Fraction(1), Fraction(5))  # zero hybrid partition Z_sharp == 0!
        R_flat = (z_end, Fraction(1), Fraction(5), Fraction(8))          # dZ_src == R_flat[0] - R_end0[0] == 0!
        dR_tune = tuple(b - a for a, b in zip(R_sharp, R_end1))
        dR_bulk = tuple(b - a for a, b in zip(R_flat, R_sharp))
        dR_src = tuple(b - a for a, b in zip(R_end0, R_flat))
        assert dR_src[0] == 0
        lhs_end = (R_end1[3] / R_end1[0] - (R_end1[1] * R_end1[2]) / (R_end1[0] ** 2)) - (
            R_end0[3] / R_end0[0] - (R_end0[1] * R_end0[2]) / (R_end0[0] ** 2)
        )
        rhs_end = (
            endpoint_linear_func(R_end0, R_end1, dR_tune)
            + endpoint_linear_func(R_end0, R_end1, dR_bulk)
            + endpoint_linear_func(R_end0, R_end1, dR_src)
        )
        assert lhs_end == rhs_end
        zero_hybrid_cases += 1
    assert zero_hybrid_cases == 16

    # 3. Verify W5 Berezin differential reciprocal L^{-6V} vs top-monomial L^{+6V} across 15 cases:
    berezin_cases = 0
    for V_sites in range(1, 6):
        for L_scale in (Fraction(2), Fraction(3), Fraction(5, 2)):
            pairs = 6 * V_sites
            factors = [Fraction((-1) ** i * (i + 2), i + 1) for i in range(pairs)]
            orig_top = prod(factors)
            mapped_top = prod(L_scale * v for v in factors)
            assert mapped_top / orig_top == L_scale ** pairs
            assert mapped_top * (L_scale ** (-pairs)) == orig_top
            berezin_cases += 1
    assert berezin_cases == 15

    # NC2-NearZeroDenominator: |N_{k+1} - N_k| <= 3^{-k} and |Z_{k+1} - Z_k| <= 3^{-k},
    # yet Z_k = 4^{-k} (no uniform floor c_p > 0) makes |S_{k+1} - S_k| -> infinity!
    diffs = []
    for k in range(1, 11):
        N_k = Fraction(1, 3 ** k)
        N_k1 = Fraction(1, 3 ** (k + 1))
        Zk = Fraction(1, 4 ** k)
        Zk1 = Fraction(1, 4 ** (k + 1))
        assert abs(N_k1 - N_k) < Fraction(1, 3 ** k)
        assert abs(Zk1 - Zk) < Fraction(1, 3 ** k)
        S_diff = abs(N_k1 / Zk1 - N_k / Zk)
        diffs.append(S_diff)
    assert all(diffs[i + 1] > diffs[i] for i in range(len(diffs) - 1))
    assert diffs[-1] == Fraction(4 ** 10, 3 ** 11) > 5

    return {
        "exact_telescoping_verified": True,
        "exact_5term_connected_ratio_identity_verified": True,
        "endpoint_frozen_zero_hybrid_controls_verified": zero_hybrid_cases,
        "w5_berezin_differential_reciprocal_controls_verified": berezin_cases,
        "cubic_cp_sensitivity_ratio_at_cp_1_10": str(cubic_witness / eps),
        "nc2_near_zero_denominator_tenth_step_jump": str(diffs[-1]),
    }


def check_budget_gate_and_nc3() -> dict:
    valid_rec = json.loads((HERE / "budget_gate_example.json").read_text(encoding="utf-8"))
    valid_out = validate_budget_receipt(valid_rec)
    assert valid_out["valid"] is True and valid_out["recommend_halt_precision_refinement"] is True

    # NC3a: diagnostic packet claiming threshold closure -> MUST REJECT
    bad_a = dict(valid_rec, diagnostic_only=True, claims_threshold_closure=True)
    # NC3b: uncovered domain error >= proved_margin -> MUST REJECT
    bad_b = dict(valid_rec, error_ledger=dict(valid_rec["error_ledger"], uncovered_domain_error="1/40000"))
    # NC3c: fixed-period N=36 packet claiming cutoff-uniform continuum progress -> MUST REJECT
    bad_c = dict(valid_rec, claims_cutoff_uniform_continuum_progress=True)

    # NC3d: non-diagnostic packet with zero denominator_lower_bound -> MUST REJECT
    bad_d = dict(valid_rec, denominator_lower_bound="0")

    rejected = 0
    for bad in (bad_a, bad_b, bad_c, bad_d):
        try:
            validate_budget_receipt(bad)
        except ValueError:
            rejected += 1
    assert rejected == 4
    return {
        "example_receipt_validation": valid_out,
        "nc3_invalid_receipts_rejected": rejected,
    }


def run_all() -> dict:
    n_src = check_sources()
    nc1 = check_nc1_cross_feedback()
    tc = check_two_cutoff_telescoping_and_nc2()
    bg = check_budget_gate_and_nc3()
    doc_path = HERE / "single_step_and_two_cutoff_closure.md"
    self_path = HERE / "verify_closure_and_budget_gate.py"
    return {
        "task": "closure-and-budget-gate",
        "issue": 180,
        "route": "wilson_majorana",
        "status": "PASS",
        "floating_point_used": False,
        "document_file": {
            "path": "n1/research/closure_gate_20261128/single_step_and_two_cutoff_closure.md",
            "git_blob": git_blob_file(doc_path),
            "sha256": sha256_file(doc_path),
        },
        "verifier_file": {
            "path": "n1/research/closure_gate_20261128/verify_closure_and_budget_gate.py",
            "git_blob": git_blob_file(self_path),
            "sha256": sha256_file(self_path),
        },
        "sources_verified": n_src,
        "nc1_cross_feedback_control": nc1,
        "two_cutoff_and_nc2_denominator_control": tc,
        "budget_gate_and_nc3_controls": bg,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--check-budget", type=Path, help="Validate a single budget-gate JSON receipt")
    args = parser.parse_args()

    if args.check_budget is not None:
        rec = json.loads(args.check_budget.read_text(encoding="utf-8"))
        print(json.dumps(validate_budget_receipt(rec), indent=2))
        return 0

    res = run_all()
    cert_path = HERE / "exact_certificate.json"
    rendered = json.dumps(res, indent=2, ensure_ascii=False) + "\n"
    if args.write_certificate:
        cert_path.write_text(rendered, encoding="utf-8")
    if args.check:
        if not cert_path.is_file() or cert_path.read_text(encoding="utf-8") != rendered:
            raise SystemExit("Certificate mismatch or missing: run with --write-certificate")
    print(json.dumps({
        "status": res["status"],
        "sources_verified": res["sources_verified"],
        "nc1_coupled_eigenvalue_interval": res["nc1_cross_feedback_control"]["coupled_eigenvalue_interval_at_c12_neg1_c21_pos1"],
        "nc2_tenth_step_jump": res["two_cutoff_and_nc2_denominator_control"]["nc2_near_zero_denominator_tenth_step_jump"],
        "nc3_rejected": res["budget_gate_and_nc3_controls"]["nc3_invalid_receipts_rejected"],
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
