#!/usr/bin/env python3
"""Exact full-space replay of the commuting-dressing transfer obstruction."""
from fractions import Fraction
import json
from pathlib import Path
import sympy as sp


def replay(m):
    fermion_dimension = 1 << (m + 1)
    dimension = (1 << m) * fermion_dimension
    identity = sp.eye(dimension)
    majoranas = []
    gauge = []
    for i in range(1, m + 1):
        chi = sp.zeros(dimension)
        mult = sp.zeros(dimension)
        for state in range(dimension):
            boson, fermion = divmod(state, fermion_dimension)
            sign = (-1) ** ((fermion & ((1 << i) - 1)).bit_count())
            chi[boson * fermion_dimension + (fermion ^ (1 << i)), state] = sign
            mult[(boson ^ (1 << (i - 1))) * fermion_dimension + fermion, state] = 1
        majoranas.append(chi)
        gauge.append(mult)
    for i in range(m):
        assert majoranas[i] ** 2 == identity
        assert gauge[i] ** 2 == identity
        for j in range(m):
            assert gauge[i] * gauge[j] == gauge[j] * gauge[i]
            assert gauge[i] * majoranas[j] == majoranas[j] * gauge[i]
            assert majoranas[i] * majoranas[j] + majoranas[j] * majoranas[i] == (
                2 * identity if i == j else sp.zeros(dimension)
            )
    omega, vacuum = 1, 0
    pairs = [((1 << (i - 1)) * fermion_dimension + 1, 1 << i)
             for i in range(1, m + 1)]

    def transfer_power(power):
        low = sp.Rational(1, 4) ** power
        high = sp.Rational(3, 4) ** power
        result = low * identity
        result[omega, omega] = 1
        result[vacuum, vacuum] = sp.Rational(1, 2) ** power
        for v, u in pairs:
            addition = (high - low) / 2
            result[v, v] += addition
            result[u, u] += addition
            result[v, u] += addition
            result[u, v] += addition
        return result

    transfer = transfer_power(1)
    parity = sp.diag(*[(-1) ** ((k % fermion_dimension).bit_count())
                       for k in range(dimension)])
    assert transfer == transfer.T
    assert transfer * parity == parity * transfer
    assert transfer.eigenvals() == {
        sp.Rational(1, 4): dimension - m - 2,
        sp.Rational(1, 2): 1,
        sp.Rational(3, 4): m,
        sp.Integer(1): 1,
    }
    for configuration in range(1 << m):
        row = sp.zeros(dimension)
        for i in range(m):
            row += (-1 if configuration & (1 << i) else 1) * majoranas[i]
        assert row * row == m * identity
    # B=sqrt(m) A: every matrix entry remains rational.
    dressed = sp.zeros(dimension)
    for chi, mult in zip(majoranas, gauge):
        dressed += chi * transfer * mult
    central = dressed.T * transfer * dressed / m
    assert central[omega, omega] == sp.Rational(1, 16) + sp.Rational(m, 32)
    power = 8 * m + 3
    denominator = sp.trace(transfer_power(power))
    numerator = sp.trace(transfer_power(8 * m) * central)
    expected_denominator = (
        1 + m * sp.Rational(3, 4) ** power + sp.Rational(1, 2) ** power
        + (dimension - m - 2) * sp.Rational(1, 4) ** power
    )
    assert denominator == expected_denominator
    assert denominator < 2
    ratio = sp.factor(numerator / denominator)
    lower = sp.Rational(m + 2, 64)
    assert ratio >= lower
    return {
        "branches": m,
        "complete_dimension": dimension,
        "thermal_steps": power,
        "vacuum_matrix_element": str(central[omega, omega]),
        "full_trace_numerator": str(numerator),
        "full_trace_denominator": str(denominator),
        "full_normalized_word": str(ratio),
        "proved_lower_bound": str(lower),
        "all_exact_checks": True,
    }


if __name__ == "__main__":
    certificate = {
        "author": "ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic",
        "human_operator": "Li Botao",
        "scope": "Exact auxiliary counterexample; no Wilson counterexample or C14 credit.",
        "results": [replay(m) for m in (1, 2, 3)],
    }
    output = Path(__file__).with_name("commuting_transfer_certificate.json")
    output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(certificate, indent=2))
