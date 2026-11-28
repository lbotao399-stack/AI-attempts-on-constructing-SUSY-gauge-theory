#!/usr/bin/env python3
"""Distinct review: full occupation trace without loading the author's routines.

This replay is auxiliary-only and excluded from the packet's primary count.
All 64 states, all six modes, the four coherent rows and both thermal images
are retained. The formula sums the original two marked transfer factors
directly into their full powers at each transition.
"""

from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def full_thermal(period, time, left, right, gamma_zero=False):
    # No same-mode trace formula is inserted; each original occupation is
    # explicitly summed. Mark=T raw T supplies two powers at either end.
    eigenvalues = []
    for state in range(64):
        bits = tuple((state >> mode) & 1 for mode in range(6))
        eigenvalues.append(F(1, 2)**(bits[0] + 1 - bits[1] + bits[2] + 1 - bits[3])
                           * F(1, 3)**(bits[4] + 1 - bits[5]))
    partition = sum(value**period for value in eigenvalues)
    value = F(0)
    transitions = 0
    rows = set()
    for state in range(64):
        for mode in range(6):
            other = state ^ (1 << mode)
            occupied = bool(state & (1 << mode))
            # Inherited four-spinor convention (c_up,c_down,-c_down^*,c_up^*).
            row = mode % 2 if occupied else (3 if mode % 2 == 0 else 2)
            canonical_sign = (-1)**((state & ((1 << mode) - 1)).bit_count())
            source_sign = canonical_sign * (-1 if not occupied and row == 2 else 1)
            gamma = (1, 1, -1, -1)[row] if gamma_zero else 1
            value += (left[mode // 2] * right[mode // 2] * source_sign**2 * gamma
                      * eigenvalues[state]**(period - time) * eigenvalues[other]**time)
            transitions += 1
            rows.add(row)
    assert transitions == 384 and rows == {0, 1, 2, 3}
    assert min(eigenvalues) > 0 and max(eigenvalues) == 1
    return partition, value / (period**3 * partition)


receipts = []
for period in (36, 39):
    time = period // 3
    q2, q3 = F(1, 2), F(1, 3)
    a2 = F(3, 4) * (q2**time - q2**(period - time)) / (1 + q2**period)
    a3 = F(4, 3) * (q3**time - q3**(period - time)) / (1 + q3**period)
    ratio = a2 / a3
    common = 1 / (1 + ratio)
    full = (common, common, common)
    electric = (common / 2, common / 2, -ratio * common)
    magnetic = (common / 2, common / 2, F(1))
    assert all(electric[i] + magnetic[i] == full[i] for i in range(3))
    assert all(0 < abs(value) <= 1 for value in full + electric + magnetic)
    partition = (1 + q2**period)**4 * (1 + q3**period)**2

    def trace(left, right, at, gamma=False):
        actual_partition, actual = full_thermal(period, at, left, right, gamma)
        assert actual_partition == partition
        return actual

    def difference(left, right, gamma=False):
        return (trace(left, right, time + 1, gamma)
                - trace(left, right, time - 1, gamma)) / 2

    for at in (time - 1, time, time + 1):
        f2 = (q2**at + q2**(period - at)) / (1 + q2**period)
        f3 = (q3**at + q3**(period - at)) / (1 + q3**period)
        for left, right in ((full, full), (full, electric), (electric, electric),
                            (electric, magnetic), (magnetic, magnetic)):
            assert trace(left, right, at, True) == 0
            assert trace(left, right, at) == (
                4 * left[0] * right[0] * f2 + 2 * left[2] * right[2] * f3) / period**3
    assert difference(full, electric) == difference(full, electric, True) == 0
    derivative_gram = [[-difference(left, right) for right in (electric, magnetic)]
                       for left in (electric, magnetic)]
    scale = a3 * (1 + 2 * ratio) / (period**3 * (1 + ratio)**2)
    assert derivative_gram == [[scale * ratio, -scale * ratio],
                               [-scale * ratio, scale * (ratio + 2)]]
    assert derivative_gram[0][0] > 0
    assert (derivative_gram[0][0] * derivative_gram[1][1]
            - derivative_gram[0][1] * derivative_gram[1][0]) == 2 * ratio * scale**2 > 0
    assert -difference(full, full) == 2 * scale > 0
    assert electric[0] * magnetic[2] - magnetic[0] * electric[2] == (
        (1 + 2 * ratio) * common**2 / 2) > 0
    receipts.append({
        "N": period, "t": time, "complete_states": 64,
        "original_coherent_transitions_per_trace": 384,
        "source_coefficients_fixed_at_all_three_times": True,
        "r_N": str(ratio), "full_self_negative_derivative": str(2 * scale),
        "derivative_gram_determinant": str(2 * ratio * scale**2),
        "both_tau_readouts": ["0", "0"],
        "all_real_combination_coefficients_checked_analytically": True,
    })

result = {
    "reviewer": "ChatGPT GPT-6 Astra Pro /root/independent_science",
    "human_operator": "Li Botao",
    "scientific_input": "1720a3f3f4ee8fa7eec212b41b415f98b860664a",
    "auxiliary_only": True,
    "excluded_from_primary_scientific_count": True,
    "did_not_import_author_verifier": True,
    "receipts": receipts,
    "reviewed_proof_sha256": sha256(ROOT / "strict_pencil_common_zero.md"),
    "author_verifier_sha256": sha256(ROOT / "verify_strict_pencil_common_zero.py"),
    "review_verifier_sha256": sha256(Path(__file__).resolve()),
}
(ROOT / "strict_pencil_common_zero_independent_trace_replay.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps({"passed": True, "complete_periods": [36, 39],
                  "states": 64, "transitions_per_trace": 384,
                  "primary_credit": "none; distinct reviewer replay"}, indent=2))
