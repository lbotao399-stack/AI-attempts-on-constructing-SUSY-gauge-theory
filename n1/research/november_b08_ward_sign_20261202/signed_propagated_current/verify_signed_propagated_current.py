#!/usr/bin/env python3
"""Exact signed-current pairing checks on complete declared finite models.

No original interacting Wilson integral is evaluated.  All four Fock states,
four spinor outputs, both thermal orientations, and independent determinant
histories are retained.  Immutable arithmetic helpers are verified before load.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys


CHECKS = 0
HISTORY_PAIRS = 0


def require(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def hashes(path):
    data = path.read_bytes()
    return {
        "byte_length": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha1": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def load_sources(directory):
    manifest = Path(__file__).with_name("signed_propagated_current_sources.json")
    records = json.loads(manifest.read_text())["sources"]
    for entry in records:
        actual = hashes(directory / entry["filename"])
        for field in actual:
            require(actual[field] == entry[field], entry["filename"] + " " + field)
    spec = importlib.util.spec_from_file_location(
        "immutable_opposite_helpers", directory / "verify_full_opposite_cut_refit.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module, records


def make_current(helper, family):
    current, electric = helper.base_marks()
    if family == "polarized":
        current = helper.empty_mark()
        for number, (r, s) in enumerate([(0, 1), (0, 2), (1, 3), (2, 3)]):
            vector = [helper.ComplexRational(number + 1),
                      helper.ComplexRational(number + 2),
                      helper.ComplexRational(-number - 1),
                      helper.ComplexRational(-number - 2)]
            current[r][s] = vector
            current[s][r] = helper.coherent_adjoint(
                [value.conjugate() for value in vector])
    return current, electric


def fixture(helper, period, family):
    global HISTORY_PAIRS
    F = Fraction
    values = tuple(F(1, 4**power) for power in range(4))
    clock = period // 3
    current, electric = make_current(helper, family)
    if family == "singular":
        values = (F(1), F(1, 4), F(1, 4), F(1))
        current = helper.empty_mark()
        epsilon = F(1, 2**clock)
        for number, (r, s) in enumerate([(0, 1), (0, 2), (3, 1), (3, 2)]):
            minus = (number+1, number+2, -number-1, -number-2)
            plus = (number+2, -number-1, number+2, -number-1)
            vector = [helper.ComplexRational(a + epsilon*b) for a,b in zip(minus, plus)]
            current[r][s] = vector
            current[s][r] = helper.coherent_adjoint([x.conjugate() for x in vector])
    dc = helper.derivative(current, values)
    if family in ("small_positive", "negative"):
        scalar = F(1, 4) if family == "small_positive" else F(-1, 3)
        electric = helper.add_marks(helper.scale_mark(F(1, 2), current),
            helper.scale_mark(F(2, 3) * (scalar - 1), helper.gamma_mark(dc)))
    magnetic = helper.add_marks(current, helper.scale_mark(-1, electric))
    residual = helper.add_marks(dc, helper.scale_mark(F(3, 4),
        helper.gamma_mark(helper.add_marks(electric, helper.scale_mark(-1, magnetic)))))
    dr = helper.derivative(residual, values)
    gamma_dc = helper.gamma_mark(dc)
    before = helper.CHECKS
    for mark, sign, label in [(current, 1, "original current"),
                              (electric, 1, "complete electric"),
                              (magnetic, 1, "complete magnetic"),
                              (dc, -1, "centered derivative"),
                              (residual, -1, "complete heavy residual"),
                              (dr, 1, "differentiated heavy residual")]:
        helper.check_source(mark, sign, label)
    require(helper.CHECKS - before == 6 * 4 * 4 * 4 * 2,
            "all outputs, odd parity and complete adjunction checked")
    pair = lambda left, right, at=clock: helper.form(left, right, values, period, at)
    c2 = pair(current, current).real
    c1 = pair(current, helper.gamma_mark(current)).real
    G = -pair(current, dc).real
    d = pair(current, gamma_dc).real
    L = G * G - d * d
    weight = lambda mark: helper.add_marks(helper.scale_mark(G, mark),
                                          helper.scale_mark(d, helper.gamma_mark(mark)))
    W = G * c2 + d * c1
    require(G > 0, "strict original scalar slope")
    require(W > 0, "strict original Wronskian")
    require(c2 > abs(c1), "full original two-reader current")
    require(pair(current, weight(gamma_dc)) == helper.ZERO,
            "current/complete differentiated null pairing")
    require(pair(weight(current), dc) == helper.ComplexRational(-L),
            "retained signed current anchor")
    actual = pair(dc, weight(residual)).real
    derivative_energy = pair(dc, weight(dc)).real
    require(pair(weight(current), dr).real == actual,
            "whole derivative moved to complete residual")
    tau1 = pair(dc, electric).real
    tau2 = pair(dc, helper.gamma_mark(electric)).real
    numerator = G * tau2 + d * tau1
    require(F(3, 2) * numerator == actual - derivative_energy,
            "original signed Ward residual identity")
    independent = F(0)
    for r in range(4):
        for s in range(4):
            g_history = -helper.contribution(current, dc, values, period, clock, r, s).real
            d_history = helper.contribution(current, gamma_dc, values, period, clock, r, s).real
            for u in range(4):
                for v in range(4):
                    independent += g_history * helper.contribution(
                        dc, helper.gamma_mark(electric), values, period, clock, u, v).real
                    independent += d_history * helper.contribution(
                        dc, electric, values, period, clock, u, v).real
                    HISTORY_PAIRS += 1
    require(independent == numerator, "two independently integrated histories")
    c2_mid = pair(current, current, F(period, 2)).real
    d2_mid = pair(dc, dc, F(period, 2)).real
    cuts = [clock, clock + 1, clock + 3]
    if period % 2 == 0:
        cuts.append(period // 2)
    output = []
    for opposite in cuts:
        reader = 2 * clock - opposite
        require(min(reader, opposite) >= 6, "six-step domain")
        k = F(reader - clock, 2)
        left = helper.transport(weight(current), values, k)
        right = helper.transport(dr, values, -k)
        anchor1 = helper.transport(dc, values, -k)
        anchor2 = helper.transport(gamma_dc, values, -k)
        require(pair(left, right).real == actual, "complete opposite-cut duality")
        require(pair(left, anchor1) == helper.ComplexRational(-L),
                "transported nonzero current anchor")
        require(pair(left, anchor2) == helper.ZERO, "transported complete null anchor")
        Q = pair(dc, dc, opposite).real
        J = pair(dc, gamma_dc, opposite).real
        require(Q > abs(J), "strict positive full derivative-current Gram")
        det = Q * Q - J * J
        h1 = pair(anchor1, right)
        h2 = pair(anchor2, right)
        v1 = (Q * h1 - J * h2) / det
        v2 = (Q * h2 - J * h1) / det
        source_remaining = helper.add_marks(right,
            helper.add_marks(helper.scale_mark(-v1, anchor1),
                             helper.scale_mark(-v2, anchor2)))
        reader_remaining = helper.add_marks(left,
            helper.add_marks(helper.scale_mark(L * Q / det, anchor1),
                             helper.scale_mark(-L * J / det, anchor2)))
        require(pair(anchor1, source_remaining) == helper.ZERO,
                "first entire source completion")
        require(pair(anchor2, source_remaining) == helper.ZERO,
                "second entire source completion")
        require(pair(anchor1, reader_remaining) == helper.ZERO,
                "first entire reader completion")
        require(pair(anchor2, reader_remaining) == helper.ZERO,
                "second entire reader completion")
        reader_norm = pair(left, left).real
        source_norm = pair(right, right).real
        reader_budget = reader_norm - L * L * Q / det
        source_removed = (Q * (h1.square() + h2.square())
                          - 2 * J * (h1.conjugate() * h2).real) / det
        source_budget = source_norm - source_removed
        center = -L * v1.real
        require(reader_budget == pair(reader_remaining, reader_remaining).real,
                "explicit propagated current remainder")
        require(source_budget == pair(source_remaining, source_remaining).real,
                "explicit differentiated residual remainder")
        require(reader_budget >= 0 and source_budget >= 0,
                "positive scalar completion budgets without Ward positivity")
        signed_difference = pair(reader_remaining, source_remaining).real
        require(actual == center + signed_difference, "signed center retained exactly")
        require(signed_difference**2 <= reader_budget * source_budget,
                "one-sided signed upper certificate")
        require(pair(reader_remaining, source_remaining).square()
                <= reader_budget * source_budget,
                "full complex Cauchy remainder")
        require(center**2 <= (reader_norm - reader_budget) * source_removed,
                "signed bound no worse than uncentered ordinary Cauchy")
        require(reader_norm == (G * G + d * d) * pair(current, current, reader).real
                + 2 * G * d * pair(current, helper.gamma_mark(current), reader).real,
                "original propagated current normalization")
        require(Q == (pair(current, current, opposite + 2).real
                      + pair(current, current, opposite - 2).real
                      - 2 * pair(current, current, opposite).real) / 4,
                "original neighboring-clock derivative square")
        require(J == (pair(current, helper.gamma_mark(current), opposite + 2).real
                      + pair(current, helper.gamma_mark(current), opposite - 2).real
                      - 2 * pair(current, helper.gamma_mark(current), opposite).real) / 4,
                "original neighboring-clock gamma derivative square")
        # Check six-step polynomial representatives without inverse transfer.
        for r in range(4):
            for s in range(4):
                for a in range(4):
                    current6 = values[r]**2 * current[r][s][a] * values[s]**2
                    residual4 = values[r] * residual[r][s][a] * values[s]
                    derivative6 = (values[r]**2 - values[s]**2) * residual4 / 2
                    require(derivative6 == values[r]**2 * dr[r][s][a] * values[s]**2,
                            "entire six-step differentiated representative")
                    require(helper.exact_power(values[r], F(reader-6, 2)) * current6
                            * helper.exact_power(values[s], F(period-reader-6, 2))
                            == helper.exact_power(values[r], F(reader-2, 2)) * current[r][s][a]
                            * helper.exact_power(values[s], F(period-reader-2, 2)),
                            "six-step padding equals original propagated current column")
        null_scalar = helper.ComplexRational(F(1, 7), F(1, 11))
        changed = helper.add_marks(right, helper.scale_mark(-null_scalar, anchor2))
        changed_h1 = pair(anchor1, changed)
        changed_h2 = pair(anchor2, changed)
        changed_v1 = (Q * changed_h1 - J * changed_h2) / det
        changed_v2 = (Q * changed_h2 - J * changed_h1) / det
        require(changed_v1 == v1 and changed_v2 == v2 - null_scalar,
                "full complex original null refit invariance")
        changed_remaining = helper.add_marks(changed,
            helper.add_marks(helper.scale_mark(-changed_v1, anchor1),
                             helper.scale_mark(-changed_v2, anchor2)))
        require(changed_remaining == source_remaining,
                "complete signed certificate invariant under opposite null refit")
        current_scalar = helper.ComplexRational(F(-2, 9), F(1, 13))
        changed = helper.add_marks(right, helper.scale_mark(-current_scalar, anchor1))
        require(pair(left, changed) == pair(left, right) + L * current_scalar,
                "non-null current subtraction pays exact signed center")
        c2_at = pair(current, current, opposite).real
        c1_at = pair(current, helper.gamma_mark(current), opposite).real
        G_at = -pair(current, dc, opposite).real
        d_at = pair(current, gamma_dc, opposite).real
        signed_null = G * c2_at + d * c1_at
        local_W = G_at * c2_at + d_at * c1_at
        short_G = -pair(current, dc, F(period, 2) - (opposite-clock)).real
        require(signed_null > 0, "positive inward signed null square")
        require(signed_null >= local_W + c2_mid * short_G,
                "quantitative inward Wronskian plus midpoint current lower bound")
        if opposite == clock or opposite == F(period, 2):
            require(signed_null == local_W + c2_mid * short_G,
                    "exact inward endpoint equalities")
        if opposite - clock >= 1:
            require(signed_null >= local_W + (opposite-clock) * c2_mid * d2_mid,
                    "midpoint derivative lower bound")
        output.append({"reader_cut": reader, "residual_cut": opposite,
                       "signed_null_positive": True, "gram_positive": True,
                       "signed_remainder_verified": True})
    if family == "polarized":
        require(G < abs(d), "complete indefinite Ward-weight case retained")
        require(derivative_energy < 0, "complete negative derivative-energy case retained")
    if family == "singular":
        require(G == abs(d) and G > 0, "complete singular Ward-weight case retained")
    return {"period": period, "family": family,
            "ward_weight": "positive" if G > abs(d) else "indefinite" if G < abs(d) else "singular",
            "derivative_energy_sign": 1 if derivative_energy > 0 else -1 if derivative_energy < 0 else 0,
            "cuts": output, "coherent_source_assertions": helper.CHECKS - before}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-cache", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    helper, sources = load_sources(args.source_cache)
    fixtures = [fixture(helper, N, family)
                for N in (36, 39, 48, 96)
                for family in ("complex_mixed", "polarized", "small_positive", "negative", "singular")]
    result = {"status": "PASS", "scope": "finite exact algebra; no interacting Wilson Haar quadrature",
              "author": "OpenAI ChatGPT, GPT-6 Astra Pro, /root/signed_pairing",
              "human_operator": "Li Botao", "primary_assertions": CHECKS,
              "inherited_coherent_source_assertions": helper.CHECKS,
              "full_fock_states_per_fixture": 4, "complete_spinor_outputs": 4,
              "independent_ordered_history_pairs": HISTORY_PAIRS,
              "opposite_cut_cases": sum(len(x["cuts"]) for x in fixtures),
              "fixtures": fixtures, "source_files": len(sources),
              "proof": hashes(Path(__file__).with_name("signed_propagated_current_bound.md")),
              "verifier": hashes(Path(__file__)),
              "source_manifest": hashes(Path(__file__).with_name("signed_propagated_current_sources.json"))}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "primary_assertions",
          "inherited_coherent_source_assertions", "independent_ordered_history_pairs",
          "opposite_cut_cases", "source_files")}))


if __name__ == "__main__":
    main()
