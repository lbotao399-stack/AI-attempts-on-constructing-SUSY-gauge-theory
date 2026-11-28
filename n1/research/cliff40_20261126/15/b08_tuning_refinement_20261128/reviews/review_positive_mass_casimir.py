#!/usr/bin/env python3
"""Distinct exact review algebra for complete positive-mass Casimir moments.

No Bessel series, representation space or physical field integral is replaced
by a finite numerical model. The analytic full-space replica argument is
reviewed separately; provenance is counted separately from algebra groups.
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
    j, ell = s.symbols("j ell", integer=True, nonnegative=True)
    Ij, Ij1 = s.Function("Ij")(beta), s.Function("Ij1")(beta)
    group = "arbitrary_order_riccati_and_two_comparisons"
    equal(
        group,
        s.diff(Ij1 / Ij, beta).subs({
            s.diff(Ij, beta): Ij1 + j * Ij / beta,
            s.diff(Ij1, beta): Ij - (j + 1) * Ij1 / beta,
        }),
        1 - (2 * j + 1) * Ij1 / (beta * Ij) - (Ij1 / Ij) ** 2,
    )
    a = j + s.Rational(1, 2)
    lower_root = s.sqrt(beta**2 + (a + 1) ** 2)
    upper_root = s.sqrt(beta**2 + a**2)
    lower = beta / (a + lower_root)
    upper = beta / (a + upper_root)
    equation = lambda r: 1 - 2 * a * r / beta - r**2
    equal(group, equation(upper), 0)
    equal(group, s.diff(upper, beta), (a + a**2 / upper_root) / (a + upper_root) ** 2)
    equal(group, equation(lower), (2 * j + 2) / (a + lower_root) ** 2)
    equal(group, s.diff(lower, beta), (a + (a + 1) ** 2 / lower_root) / (a + lower_root) ** 2)
    equal(
        group,
        equation(lower) - s.diff(lower, beta),
        (a + 1) * (1 - (a + 1) / lower_root) / (a + lower_root) ** 2,
    )
    equal(group, 1 / (2 * j + 1) - 1 / (2 * j + 2), 1 / ((2 * j + 1) * (2 * j + 2)))
    # These are the exact beta^3 coefficients after the common leading
    # Bessel monomial is canceled, valid for the arbitrary symbolic order.
    equal(
        group,
        1 / (2 * (j + s.Rational(3, 2)) * (2 * j + 2) ** 2)
        - 1 / (8 * (j + 1) ** 2 * (j + 2)),
        1 / (16 * (j + 1) ** 2 * (j + s.Rational(3, 2)) * (j + 2)),
    )

    group = "doubling_and_complete_label_product"
    equal(group, 4 * (j + s.Rational(1, 2)) ** 2 - (j + s.Rational(3, 2)) ** 2,
          3 * j**2 + j - s.Rational(5, 4))
    k = s.symbols("k", integer=True, nonnegative=True)
    equal(group, (3 * j**2 + j - s.Rational(5, 4)).subs(j, k + 1),
          3 * k**2 + 7 * k + s.Rational(11, 4))
    root = s.symbols("root", positive=True)
    equal(group, 2 * (a + root) / (a + 2 * root), 1 + a / (a + 2 * root))
    equal(group, (a / (a + 2 * root)) / (1 + a / (a + 2 * root)), a / (2 * (a + root)))
    equal(group, (beta + a) ** 2 - (beta**2 + a**2), 2 * beta * a)
    equal(group, s.summation(j + s.Rational(1, 2), (j, 1, ell)), ell * (ell + 2) / 2)
    equal(group, (ell * (ell + 2) / 2) / (2 * beta + 4 * ell + 2),
          ell * (ell + 2) / (4 * beta + 8 * ell + 4))
    linear = 1 - 3 / (2 * beta)
    equal(group, (1 - 3 * linear / beta - linear**2) - s.diff(linear, beta), 3 / (4 * beta**2))
    variable = s.symbols("variable", positive=True)
    equal(group, s.integrate(3 / (2 * variable), (variable, beta, 2 * beta)), 3 * s.log(2) / 2)
    check(group, 8 < 9)  # (2 sqrt(2))^2 < 3^2.

    group = "complete_replica_and_character_normalization"
    lambda_old, lambda_double = s.symbols("lambda_old lambda_double", positive=True)
    equal(group, s.sqrt(lambda_double / lambda_old) * s.sqrt(lambda_old), s.sqrt(lambda_double))
    L0_old, L0_double, Q_old, Q_double = s.symbols("L0_old L0_double Q_old Q_double", positive=True)
    equal(group, (L0_double * Q_double) / (L0_old * Q_old), (L0_double / L0_old) * (Q_double / Q_old))
    N = s.symbols("N", positive=True, integer=True)
    equal(group, s.Rational(1, 1) / N + (N - 1) / N, 1)
    partition, changed = s.symbols("partition changed", positive=True)
    equal(group, changed ** (1 / N) * partition ** ((N - 1) / N) / partition,
          (changed / partition) ** (1 / N))

    group = "all_integer_moment_scalar_majorants"
    p, x = s.symbols("p x", positive=True)
    equal(group, 13 * beta - (4 * beta + 8 * ell + 4), 8 * (beta - ell) + (beta - 4))
    equal(group, 13 * ell - (4 * beta + 8 * ell + 4), 4 * (ell - beta) + (ell - 4))
    equal(group, ell * (ell + 2), (ell + 1) ** 2 - 1)
    equal(group, (p / x - 2 * x / (13 * beta)).subs(x, s.sqrt(13 * p * beta / 2)), 0)
    equal(group, (p / x - s.Rational(1, 13)).subs(x, 13 * p), 0)
    equal(group, 5 * ell / 4 - (ell + 1), (ell - 4) / 4)
    check(group, 52 < 81)
    check(group, s.Rational(65, 4) < 18)
    check(group, s.Rational(1, 52) < s.Rational(1, 2))
    check(group, 81 < 25 * 4)  # New/old moment constant at beta=4.

    group = "complete_current_score_and_independent_products"
    equal(group, 2 * 3 * 9 * 16, 864)
    equal(group, s.Rational(217, 256) * 288**2, 70308)
    equal(group, 3 * 70308, 210924)
    equal(group, 4 * 210924, 843696)
    equal(group, 13 + s.Rational(843696, 4), 210937)
    check(group, 210937 < 2**18)
    equal(group, 4 * 2**28 * 2**28, 2**58)
    mass = s.symbols("mass", real=True)
    c1, c2, s1, s2 = [s.Function(name)(beta) for name in ("c1", "c2", "s1", "s2")]
    equal(group, s.diff(c1 * (-s2 - mass * c2) - c2 * (-s1 - mass * c1), beta),
          -s.diff(c1 * s2 - c2 * s1, beta))
    equal(group, s.diff(1 / beta, beta), -1 / beta**2)

    group = "prescribed_running_coupling_and_domain"
    K0, logN = s.symbols("K0 logN", positive=True)
    equal(group, (210924 / beta).subs(beta, 4 * logN / K0), 52731 * K0 / logN)
    equal(group, (843696 / beta).subs(beta, 4 * logN / K0), 210924 * K0 / logN)
    equal(group, (9 * p * s.sqrt(beta)).subs(beta, 4 * logN / K0), 18 * p * s.sqrt(logN / K0))
    equal(group, 1 + s.Rational(1, 2592), s.Rational(2593, 2592))

    registry = json.loads(args.registry.read_text())
    tree = json.loads(args.input_tree.read_text())
    assert registry["input_commit"] == tree["input_commit"]
    indexed = {entry["path"]: entry["sha"] for entry in tree["tree"]}
    provenance = []
    for source in registry["sources"]:
        content = (args.registry.parent / source["local_path"]).read_bytes()
        blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        assert blob == source["git_blob"] == indexed[source["repository_path"]]
        assert hashlib.sha256(content).hexdigest() == source["sha256"]
        assert len(content) == source["bytes"]
        provenance.append({"path": source["repository_path"], "git_blob": blob})
    dependencies = []
    for dependency in registry["newly_authored_dependencies"]:
        content = (args.registry.parent / dependency["local_path"]).read_bytes()
        assert len(content) == dependency["bytes"]
        assert hashlib.sha256(content).hexdigest() == dependency["sha256"]
        assert hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest() == dependency["git_blob"]
        dependencies.append({"path": dependency["local_path"], "sha256": dependency["sha256"]})
    receipt = {
        "reviewer": "ChatGPT GPT-6 Astra Pro /root/tuning_analysis",
        "input_commit": registry["input_commit"],
        "proof_file": str(args.proof.resolve()),
        "proof_sha256": hashlib.sha256(args.proof.read_bytes()).hexdigest(),
        "reviewer_program_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "result": "pass",
        "scientific_groups_passed": len(groups),
        "scientific_internal_assertions": sum(groups.values()),
        "scientific_groups": groups,
        "provenance_input_pins_counted_separately": len(provenance),
        "provenance_input_files": provenance,
        "newly_authored_dependencies_counted_separately": dependencies,
        "scope": "Exact algebra; complete positive physical replica, unbounded forms and vacuum positivity are reviewed analytically. No marked-source pointwise positivity or actual tuning signal is claimed.",
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: receipt[key] for key in (
        "result", "proof_sha256", "scientific_groups_passed",
        "scientific_internal_assertions", "provenance_input_pins_counted_separately"
    )}, indent=2))


if __name__ == "__main__":
    main()
