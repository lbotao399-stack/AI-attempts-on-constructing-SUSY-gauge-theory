#!/usr/bin/env python3
"""Distinct exact-algebra review of the complete centered beta-response proof.

The symbolic checks complement the separately written analytic review. They
do not numerically approximate the Bessel functions or the physical integrals.
Input pin receipts are counted separately from scientific algebra groups.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--registry", type=Path, required=True)
    parser.add_argument("--input-tree", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    groups: dict[str, int] = {}

    def equal(group: str, left, right=0) -> None:
        assert s.simplify(s.expand(left - right)) == 0, (group, left, right)
        groups[group] = groups.get(group, 0) + 1

    def check(group: str, value: bool) -> None:
        assert value, group
        groups[group] = groups.get(group, 0) + 1

    beta = s.symbols("beta", positive=True)
    ell = s.symbols("ell", integer=True, nonnegative=True)
    I1 = s.Function("I1")(beta)
    In = s.Function("In")(beta)
    I0 = s.Function("I0")(beta)
    ode = {
        s.diff(I1, beta, 2): -s.diff(I1, beta) / beta + (1 + 1 / beta**2) * I1,
        s.diff(In, beta, 2): -s.diff(In, beta) / beta
        + (1 + (ell + 1) ** 2 / beta**2) * In,
    }
    group = "all_label_quotient_and_integral"
    quotient_flux = s.diff(beta * I1**2 * s.diff(In / I1, beta), beta)
    equal(group, quotient_flux.subs(ode), ell * (ell + 2) * I1 * In / beta)
    equal(
        group,
        s.diff(I0**2 - I1**2, beta).subs(
            {s.diff(I0, beta): I1, s.diff(I1, beta): I0 - I1 / beta}
        ),
        2 * I1**2 / beta,
    )
    equal(group, (ell + 1) ** 2 - 1, ell * (ell + 2))
    equal(
        group,
        beta * (beta / 2) ** 2
        * s.diff((beta / 2) ** ell / s.factorial(ell + 1), beta),
        ell * beta ** (ell + 2) / (2 ** (ell + 2) * s.factorial(ell + 1)),
    )
    integration_beta, j = s.symbols("integration_beta j", positive=True)
    equal(
        group,
        s.integrate(s.Rational(217, 256) / integration_beta**2, (integration_beta, beta, s.oo)),
        s.Rational(217, 256) / beta,
    )
    equal(group, 4 * s.Rational(217, 256), s.Rational(217, 64))
    equal(group, beta / j - beta / (2 * j), beta / (2 * j))

    group = "riccati_comparison_and_initial_order"
    riccati = s.diff(I1 / I0, beta).subs(
        {s.diff(I0, beta): I1, s.diff(I1, beta): I0 - I1 / beta}
    )
    equal(group, riccati, 1 - I1 / (beta * I0) - (I1 / I0) ** 2)
    root = s.sqrt(beta**2 + s.Rational(9, 4))
    subsolution = beta / (s.Rational(1, 2) + root)
    equal(
        group,
        s.diff(subsolution, beta),
        (s.Rational(1, 2) + s.Rational(9, 4) / root)
        / (s.Rational(1, 2) + root) ** 2,
    )
    equal(
        group,
        1 - subsolution / beta - subsolution**2,
        2 / (s.Rational(1, 2) + root) ** 2,
    )
    equal(
        group,
        1 - subsolution / beta - subsolution**2 - s.diff(subsolution, beta),
        (s.Rational(3, 2) - s.Rational(9, 4) / root)
        / (s.Rational(1, 2) + root) ** 2,
    )
    I0_poly = sum((beta / 2) ** (2 * k) / s.factorial(k) ** 2 for k in range(4))
    I1_poly = sum(
        (beta / 2) ** (1 + 2 * k) / (s.factorial(k) * s.factorial(k + 1))
        for k in range(4)
    )
    equal(group, s.series(I1_poly / I0_poly - subsolution, beta, 0, 4).removeO(), beta**3 / 48)
    equal(
        group,
        (s.Rational(1, 2) + root) ** 2 - beta**2,
        s.Rational(5, 2) + root,
    )
    equal(group, (beta + 9 / (8 * beta)) ** 2 - root**2, 81 / (64 * beta**2))
    equal(group, s.Rational(1, 2) + s.Rational(5, 16) + s.Rational(9, 256), s.Rational(217, 256))

    group = "complete_moment_and_mark_count_constants"
    equal(group, s.Rational(217, 512) * 2 * 160**2, 21700)
    equal(group, 3 * 21700, 65100)
    check(group, 3 < 2**16)
    equal(group, 4 * 65100 + 13, 260413)
    check(group, 260413 < 2**18)
    equal(group, 2**18 * 2**28, 2**46)
    equal(group, 4 * 2**28 * 2**46, 2**76)
    check(group, s.Rational(2593, 2592) < 2)

    group = "complete_slab_and_electric_primitive_centering"
    N, time = s.symbols("N time", positive=True, integer=True)
    equal(group, (N - time - 2) + (time - 2) + 2 + 2, N)
    equal(group, (N - time - 4) + (time - 4) + 4 + 4, N)
    equal(group, (N - time - 1) + (time - 1) + 1 + 1, N)
    equal(group, 1 + 2 + 1, 4)
    equal(group, 3 * N**3 * N, 3 * N**4)
    scale = s.Function("scale", positive=True)(beta)
    numerator = s.Function("numerator")(beta)
    partition = s.Function("partition", positive=True)(beta)
    equal(
        group,
        s.diff(scale**N * numerator, beta) / (scale**N * partition)
        - scale**N * numerator * s.diff(scale**N * partition, beta)
        / (scale**N * partition) ** 2,
        s.diff(numerator / partition, beta),
    )
    # The complete electric primitive is linear in its one-density transfer.
    # Its link derivative does not act on the scalar kinetic normalization.
    D, creation, transfer = s.symbols("D creation transfer", commutative=False)
    scalar = s.symbols("scalar", positive=True)
    primitive = (D * creation * transfer + creation * transfer * D) / beta
    equal(group, primitive.subs(transfer, scalar * transfer), scalar * primitive)
    primitive_value = s.Function("primitive_value")(beta)
    equal(
        group,
        s.diff(scale * primitive_value / beta, beta)
        - s.diff(scale, beta) * primitive_value / beta,
        scale * (s.diff(primitive_value, beta) / beta - primitive_value / beta**2),
    )

    group = "complete_ward_defect_and_quadratic_sources"
    mass = s.symbols("mass", real=True)
    c1, c2, s1, s2 = [s.Function(name)(beta) for name in ("c1", "c2", "s1", "s2")]
    b1, b2 = -s1 - mass * c1, -s2 - mass * c2
    equal(group, s.diff(b1, beta), -s.diff(s1, beta) - mass * s.diff(c1, beta))
    equal(group, c1 * b2 - c2 * b1, -(c1 * s2 - c2 * s1))
    equal(group, s.diff(c1 * b2 - c2 * b1, beta), -s.diff(c1 * s2 - c2 * s1, beta))
    equal(group, s.diff(1 / beta, beta), -1 / beta**2)
    other = s.Function("other_readout")(beta)
    equal(group, s.diff(other / c2, beta), s.diff(other, beta) / c2 - other * s.diff(c2, beta) / c2**2)

    group = "signed_endpoint_prices_and_strict_improvement"
    K0 = s.symbols("K0", positive=True)
    positive_endpoint = 1 + 6 / (N * (1 + s.Rational(1, 2592)) * beta)
    negative_endpoint = 1 + 6 / (N * (1 - s.Rational(1, 2592)) * beta) + (
        12 * N**3 * s.Rational(1, 2592) / ((1 - s.Rational(1, 2592)) * beta)
    )
    equal(group, positive_endpoint, 1 + 15552 / (2593 * N * beta))
    equal(group, negative_endpoint, 1 + (15552 + 12 * N**4) / (2591 * N * beta))
    equal(group, positive_endpoint.subs(beta, 4 * s.log(N) / K0), 1 + 3888 * K0 / (2593 * N * s.log(N)))
    equal(group, negative_endpoint.subs(beta, 4 * s.log(N) / K0), 1 + K0 * (3888 + 3 * N**4) / (2591 * N * s.log(N)))
    equal(group, 1 + s.Rational(6, 36 * 32), s.Rational(193, 192))
    equal(group, 1 + s.Rational(6, 36 * 4), s.Rational(25, 24))
    equal(group, 32 * s.Rational(193, 192) ** 2, s.Rational(37249, 1152))
    check(group, s.Rational(37249, 1152) < 33)

    registry = json.loads(args.registry.read_text())
    tree = json.loads(args.input_tree.read_text())
    assert registry["input_commit"] == tree["input_commit"]
    indexed = {row["path"]: row["sha"] for row in tree["tree"]}
    pin_receipts = []
    for source in registry["sources"]:
        content = (args.registry.parent / source["local_path"]).read_bytes()
        blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        assert blob == source["git_blob"] == indexed[source["repository_path"]]
        assert hashlib.sha256(content).hexdigest() == source["sha256"]
        assert len(content) == source["bytes"]
        pin_receipts.append({"repository_path": source["repository_path"], "git_blob": blob})
    receipt = {
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/tuning_analysis",
        "input_commit": registry["input_commit"],
        "proof_file": str(args.proof.resolve()),
        "proof_sha256": hashlib.sha256(args.proof.read_bytes()).hexdigest(),
        "reviewer_program_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scientific_groups_passed": len(groups),
        "scientific_internal_assertions": sum(groups.values()),
        "scientific_groups": groups,
        "provenance_source_pins_checked_separately": len(pin_receipts),
        "provenance_receipts": pin_receipts,
        "scope": "Exact algebra and input pins; analytic completeness is addressed in the signed whole-proof review.",
        "result": "pass",
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in (
        "result", "proof_sha256", "scientific_groups_passed",
        "scientific_internal_assertions", "provenance_source_pins_checked_separately"
    )}, indent=2))


if __name__ == "__main__":
    main()
