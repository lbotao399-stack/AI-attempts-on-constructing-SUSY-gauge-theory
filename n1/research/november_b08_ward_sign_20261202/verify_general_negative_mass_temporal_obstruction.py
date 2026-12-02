#!/usr/bin/env python3
"""Exact algebra checks for the negative-mass endpoint obstruction.

These checks do not evaluate an interacting gauge integral.  The norm,
Pfaffian, and general-cutoff conclusions are proved in the adjacent note.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


def main() -> None:
    m = sp.Symbol("m", real=True)
    u = sp.Symbol("u", nonzero=True)
    k = sp.Symbol("k", integer=True, positive=True)
    assertions = 0
    for gamma0 in (sp.Integer(-1), sp.Integer(1)):
        centered = (u - 1 / u) / 2
        cosine = (u + 1 / u) / 2
        temporal = 1 + m - cosine + gamma0 * centered
        left = gamma0 * (1 + m + cosine + gamma0 * centered) / (2 * (1 + m))
        expected = centered + m * (2 + m) * gamma0 / (2 * (1 + m))
        assert sp.factor(left * temporal - expected) == 0
        assertions += 1

        temporal_adjoint = temporal.subs(u, 1 / u)
        expected_square = (1 + m) ** 2 + 1 - (1 + m) * (u + 1 / u)
        assert sp.factor(temporal_adjoint * temporal - expected_square) == 0
        assertions += 1

        unitary = cosine + gamma0 * centered
        assert sp.factor(unitary * unitary.subs(u, 1 / u) - 1) == 0
        assertions += 1

        assert sp.factor(left.subs(u, 1) - gamma0 * (2 + m) / (2 * (1 + m))) == 0
        assertions += 1

    coefficient = -m * (2 + m) / (2 * (1 + m))
    envelope = (2 + m) / (2 * (1 + m))
    assert sp.factor(envelope / coefficient + 1 / m) == 0
    assertions += 1
    assert coefficient.subs(m, -sp.Rational(1, 2)) == sp.Rational(3, 4)
    assertions += 1
    assert envelope.subs(m, -sp.Rational(1, 2)) == sp.Rational(3, 2)
    assertions += 1
    assert sp.limit(envelope / coefficient, m, -1, dir="+") == 1
    assertions += 1

    degree = 12 * (3 * k) ** 4 - 2 * k
    determinant_degree = degree - 1
    assert sp.expand(degree / 2) == 486 * k ** 4 - k
    assertions += 1
    assert sp.expand((determinant_degree + 1) / 2) == 486 * k ** 4 - k
    assertions += 1
    assert sp.expand((6 * (3 * k) ** 4) / 2) == 243 * k ** 4
    assertions += 1

    # The inherited complete coefficient sum and endpoint constants.
    assert 288 * sp.Rational(16, 15) == sp.Rational(1536, 5)
    assertions += 1
    assert sp.Rational(1536, 5) < 512 < 576
    assertions += 1
    assert 288 * 2 == 576
    assertions += 1
    assert 6 * 2 == 12  # all six plaquettes per original site
    assertions += 1

    here = Path(__file__).resolve().parent
    proof = here / "general_negative_mass_temporal_obstruction.md"
    result = {
        "status": "PASS",
        "exact_assertions": assertions,
        "method": "symbolic rational Laurent identities and integer arithmetic",
        "gamma_eigenvalues_checked": [-1, 1],
        "full_physical_spinor_projection": False,
        "interacting_integral_evaluated": False,
        "score_claim": False,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

