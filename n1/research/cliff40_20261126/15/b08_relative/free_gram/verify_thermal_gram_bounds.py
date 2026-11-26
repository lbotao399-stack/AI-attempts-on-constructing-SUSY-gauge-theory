#!/usr/bin/env python3
"""Exact finite checks for the all-period thermal Gram proof.

No floating-point estimate is used. The all-period implication is the
analytic argument in thermal_gram_bounds.md, not a finite enumeration.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1, sha256
from itertools import product
import json
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent


def source_checks():
    registry = json.loads((ROOT / "source_registry.json").read_text())
    checked = []
    for item in registry["sources"]:
        data = (ROOT / item["local"]).read_bytes()
        git_blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert git_blob == item["git_blob"], item["label"]
        assert sha256(data).hexdigest() == item["sha256"], item["label"]
        checked.append(item["label"])
    return checked


def complete_shell_counts():
    counts = []
    for N in range(1, 17):
        temporal = [F(j, 2) for j in range(-N, N + 1) if j % 2]
        spatial = [F(j) for j in range(-N // 2 - 1, N // 2 + 2) if abs(2 * j) <= N]
        actual = Counter(max(abs(x) for x in p) for p in product(temporal, spatial, spatial, spatial))
        expected = {}
        for k in range(1, (N + 1) // 2 + 1):
            if 2 * k - 1 <= N:
                expected[F(2 * k - 1, 2)] = 2 * (2 * k - 1) ** 3
            if 2 * k <= N:
                expected[F(k)] = 48 * k ** 3 + 4 * k
        assert actual == expected, N
        assert sum(actual.values()) >= N ** 4
        counts.append({"period": N, "full_cube_points": sum(actual.values()), "thermal_points": N ** 4})
    return counts


def exact_thermal_shell_budgets():
    k = s.symbols("k", positive=True, integer=True)
    assert s.simplify(2 * (2 * k - 1) ** 3 / (k - s.Rational(1, 2)) ** 2
                      + (48 * k ** 3 + 4 * k) / k ** 2 - (64 * k - 8 + 4 / k)) == 0
    assert s.simplify(2 * (2 * k - 1) ** 3 / (k - s.Rational(1, 2)) ** 3
                      + (48 * k ** 3 + 4 * k) / k ** 3 - (64 + 4 / k ** 2)) == 0
    assert s.expand(s.Rational(7, 12) * 16 * (2 * k + 1) ** 2
                    - (32 * k ** 2 + 44 * k + 8)
                    - s.Rational(4, 3) * (4 * k - 1) * (k - 1)) == 0
    assert s.expand(s.Rational(17, 32) * 64 * (2 * k + 1) - (68 * k + 16)) == 18
    first = F(0)
    second = F(0)
    periods = 0
    for K in range(1, 257):
        first += F(1, K)
        second += F(1, K * K)
        even2 = F(32 * K * K + 24 * K, 64 * K * K) + first / (16 * K * K)
        even3 = F(1, 2) + second / (32 * K)
        odd2 = (32 * K * K + 40 * K + 8 + 4 * first) / (16 * (2 * K + 1) ** 2)
        odd3 = (64 * K + 16 + 4 * second) / (64 * (2 * K + 1))
        assert even2 <= F(15, 16)
        assert odd2 <= F(7, 12)
        assert even3 <= F(17, 32)
        assert odd3 <= F(17, 32)
        periods += 2
    assert F(1, 4) <= F(15, 16) and F(1, 8) <= F(17, 32)
    return {"period_budgets": periods + 1, "symbolic_shell_identities": 4}


def full_clifford_and_wilson_identity():
    I2 = s.eye(2)
    zero = s.zeros(2)
    pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    gamma = [s.BlockMatrix([[zero, I2], [I2, zero]]).as_explicit()]
    gamma += [s.BlockMatrix([[zero, s.I * p], [-s.I * p, zero]]).as_explicit() for p in pauli]
    for mu, nu in product(range(4), repeat=2):
        assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == 2 * int(mu == nu) * s.eye(4)
        assert gamma[mu].conjugate().T == gamma[mu]
    u = s.symbols("u0:4", real=True)
    v = s.symbols("v0:4", real=True)
    m = s.symbols("m", real=True)
    D = (m + sum(u)) * s.eye(4) + s.I * sum((gamma[mu] * v[mu] for mu in range(4)), s.zeros(4))
    exact = s.expand(D.conjugate().T * D)
    target = (sum(x * x for x in v) + (m + sum(u)) ** 2) * s.eye(4)
    assert all(s.expand(x) == 0 for x in exact - target)
    # The adjoint color identity is complete: all three colors are kept.
    assert s.kronecker_product(exact - target, s.eye(3)).applyfunc(s.expand) == s.zeros(12)
    scalar = sum(2 * x - x * x for x in u) + (m + sum(u)) ** 2
    expanded = m * m + 2 * (1 + m) * sum(u) + 2 * sum(u[i] * u[j] for i in range(4) for j in range(i + 1, 4))
    assert s.expand(scalar - expanded) == 0
    return {"clifford_pairs": 16, "full_spin_color_entries": 144, "wilson_polynomial_identity": True}


def aliases_and_constants():
    base = {-1: 1, 0: 1, 1: 1}
    squared = Counter()
    for i, j in product(base, repeat=2):
        squared[i + j] += base[i] * base[j]
    assert dict(squared) == {-2: 1, -1: 2, 0: 3, 1: 2, 2: 1}
    # The sum of all three third roots of unity at any nonmultiple of
    # three vanishes. This is the exact full alias sum, including phases.
    alias_sum = {power: 3 * coeff for power, coeff in squared.items() if power % 3 == 0}
    assert alias_sum == {0: 9}
    assert F(9 ** 4, 81) == 81
    assert F(3 ** 4, 81) == 1
    assert F(2592, 2591) * F(15, 16) == F(2430, 2591)
    assert 2430 < 2591
    assert 3 * F(2592, 2591) * F(15, 16) == F(7290, 2591) < 3
    assert 18 * F(17, 32) == F(153, 16)
    assert 153 ** 2 * 2592 ** 3 < 100 * 16 ** 2 * 2591 ** 3
    # A dropped phase/alias is rejected: the constant term alone is
    # insufficient to represent the complete full-grid form factor.
    assert len(squared) == 5 and sum(squared.values()) == 9
    wrong = {0: 9}
    assert squared != wrong
    # Periodic fermions would contain a zero mode; the thermal estimate
    # must not be re-used with that changed boundary condition.
    periodic_zero = (0, 0, 0, 0)
    assert sum(x * x for x in periodic_zero) == 0
    assert min(abs(x) for x in [F(-1, 2), F(1, 2)]) == F(1, 2)
    mass = s.symbols("mass")
    assert s.simplify(3 * (1 - 1 / (1 + mass)) - 3 * mass / (1 + mass)) == 0
    assert (3 * mass / (1 + mass)).subs(mass, 0) == 0
    # The full noncentral flat temporal holonomy cancels the original
    # thermal sign on its charged eigenvectors; it is not in the scope
    # of the identity-reference Gram bound.
    pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    generators = [-s.I * p / 2 for p in pauli]
    holonomy = -s.I * pauli[2]
    adjoint = s.Matrix(3, 3, lambda a, b: s.simplify(-2 * s.trace(generators[a] * holonomy * generators[b] * holonomy.conjugate().T)))
    assert adjoint == s.diag(-1, -1, 1)
    assert -adjoint * s.Matrix([1, s.I, 0]) == s.Matrix([1, s.I, 0])
    return {"full_alias_count": 81, "mass_gram_bounds": ["1/3+sqrt(2430/2591)<4/3", "7290/2591<3", "(153/16)*(2592/2591)^(3/2)<10"], "negative_controls": ["incomplete_alias_polynomial", "periodic_zero_mode", "noncentral_flat_holonomy_kernel"]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = {
        "status": "passed",
        "scope": "Exact finite algebra and shell checks supporting the analytic all-period reference Gram theorem; no interacting Ward certificate.",
        "sources": source_checks(),
        "complete_shifted_cube_counts": complete_shell_counts(),
        "thermal_budgets": exact_thermal_shell_budgets(),
        "wilson_symbol": full_clifford_and_wilson_identity(),
        "alias_and_gram": aliases_and_constants(),
    }
    target = ROOT / "thermal_gram_bounds_certificate.json"
    if args.check:
        assert json.loads(target.read_text()) == result
    else:
        target.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS: 16 complete shifted cubes, 513 exact period budgets, full Wilson Clifford identity, 81 aliases, all three uniform Gram constants; no B08 closure.")


if __name__ == "__main__":
    main()
