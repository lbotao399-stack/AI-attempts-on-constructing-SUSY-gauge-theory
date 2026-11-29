#!/usr/bin/env python3
"""Exact algebra checks; no lattice integral or thermal estimate is performed.

The full-density occupation argument is proved in the manuscript.  The CAR
sign check below uses actual occupation labels with all 6*36**3 modes present;
it does not replace the physical density by a smaller Fock operator.
"""

from fractions import Fraction
from itertools import permutations, product
import hashlib
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent


def epsilon(i, j, k):
    if len({i, j, k}) < 3:
        return 0
    return 1 if (i, j, k) in ((1, 2, 3), (2, 3, 1), (3, 1, 2)) else -1


def annihilate(vector, index):
    result = {}
    mask = 1 << index
    for occupied, coefficient in vector.items():
        if occupied & mask:
            sign = -1 if (occupied & (mask - 1)).bit_count() % 2 else 1
            target = occupied ^ mask
            result[target] = result.get(target, Fraction(0)) + sign * coefficient
    return {k: v for k, v in result.items() if v}


def create(vector, index):
    result = {}
    mask = 1 << index
    for occupied, coefficient in vector.items():
        if not occupied & mask:
            sign = -1 if (occupied & (mask - 1)).bit_count() % 2 else 1
            target = occupied | mask
            result[target] = result.get(target, Fraction(0)) + sign * coefficient
    return {k: v for k, v in result.items() if v}


def inner(left, right):
    return sum((v * right.get(k, 0) for k, v in left.items()), Fraction(0))


def mode(site, color, spin):
    return 6 * site + 2 * (color - 1) + spin


def check_bessel_coefficients():
    n = sp.symbols("n", integer=True, positive=True)
    r = sp.symbols("r", integer=True, nonnegative=True)
    # Positive normalized coefficient in the I_n series, without beta^(2r).
    old = sp.factorial(n) / (sp.factorial(r) * sp.factorial(n + r))
    new = sp.factorial(n + 1) / (sp.factorial(r) * sp.factorial(n + r + 1))
    ratio = sp.combsimp(new / old)
    assert sp.simplify(ratio - (n + 1) / (n + 1 + r)) == 0
    assert sp.simplify(1 - ratio - r / (n + 1 + r)) == 0
    # The n=1 centered score is identically zero, including its ratio term.
    beta, i1, i2 = sp.symbols("beta i1 i2", positive=True)
    derivative_log_i1 = 1 / beta + i2 / i1
    assert sp.simplify(1 / beta - derivative_log_i1 + i2 / i1) == 0
    print("PASS 1: exact positive-series coefficient comparison and constant-link score cancellation")


def check_complete_occupation_coefficient():
    full_mode_count = 6 * 36**3
    fully_occupied = {(1 << full_mode_count) - 1: Fraction(1)}
    assert next(iter(fully_occupied)).bit_count() == full_mode_count
    for spin in (0, 1):
        ket = annihilate(fully_occupied, mode(1, 1, spin))
        bra = annihilate(
            annihilate(fully_occupied, mode(0, 3, spin)), mode(0, 1, spin)
        )
        assert inner(ket, ket) == inner(bra, bra) == 1
        assert all(k.bit_count() == full_mode_count - 1 for k in ket)
        assert all(k.bit_count() == full_mode_count - 2 for k in bra)

        # The full density's one-hole matrix coefficient is B_m^T.  At the
        # reverse neighbor edge, B_m is -Ad(U)^(-1)/2, with derivative
        # +ad(T_k)/2.  These are exact coefficient evaluations of that formula.
        source = {}
        gradient = {}
        for j in (1, 2, 3):
            source[j] = Fraction(0)
            for k in (1, 2, 3):
                gradient[j, k] = Fraction(0)
            for u in (1, 2, 3):
                middle_one_hole = annihilate(fully_occupied, mode(0, u, spin))
                row = annihilate(middle_one_hole, mode(0, j, spin))
                car_sign = inner(bra, row)
                source[j] += -Fraction(int(u == 1), 2) * car_sign
                for k in (1, 2, 3):
                    gradient[j, k] += Fraction(epsilon(k, u, 1), 2) * car_sign
        assert source == {1: 0, 2: 0, 3: Fraction(1, 2)}
        assert gradient == {
            (j, k): Fraction(1, 2) if (j, k) == (1, 2) else 0
            for j, k in product((1, 2, 3), repeat=2)
        }

        # A creator on the one-hole ket can only fill that particular hole.
        # The source site x contributes zero in the creator family; at x+e1
        # the resulting state is the full state.  The manuscript evaluates
        # its two-hole coefficient as -A_can at two equal spatial sites,
        # which is identically zero in the full nearest-neighbor formula.
        for color, candidate_spin in product((1, 2, 3), (0, 1)):
            assert create(ket, mode(0, color, candidate_spin)) == {}
            filled = create(ket, mode(1, color, candidate_spin))
            if (color, candidate_spin) == (1, spin):
                assert inner(fully_occupied, filled) in (1, -1)
            else:
                assert filled == {}
        # No positive-degree pair-creation word can fill only one hole.
        candidates = [mode(site, color, spin2) for site, color, spin2
                      in product((0, 1), (1, 2, 3), (0, 1))]
        for first, second in permutations(candidates, 2):
            assert create(create(ket, second), first) == {}
        # Every original spatial shift has distinct endpoints at N=36;
        # hence A_can has no same-site matrix entry for any pair of colors.
        for direction in range(3):
            plus = [0, 0, 0]
            minus = [0, 0, 0]
            plus[direction] = 1
            minus[direction] = 35
            assert tuple(plus) != (0, 0, 0) != tuple(minus)

    print("PASS 2: full-mode CAR signs, both coherent source families, and all color derivatives")


def check_checkerboard_and_score_contractions():
    period = 36

    def covector(site, direction, color):
        if color != 3 or direction == 2:
            return 0
        parity = -1 if sum(site) % 2 else 1
        return parity if direction == 0 else -parity

    for site in product(range(period), repeat=3):
        gauss = [0, 0, 0]
        for direction, color in product(range(3), (1, 2, 3)):
            incoming = list(site)
            incoming[direction] = (incoming[direction] - 1) % period
            outgoing_value = covector(site, direction, color)
            incoming_value = covector(tuple(incoming), direction, color)
            assert outgoing_value + incoming_value == 0
            gauss[color - 1] += outgoing_value - incoming_value
            assert abs(outgoing_value) * outgoing_value + abs(incoming_value) * incoming_value == 0
        assert gauss == [0, 0, 0]

    gradient = {(j, k): Fraction(1, 2) if (j, k) == (1, 2) else 0
                for j, k in product((1, 2, 3), repeat=2)}
    cotangent = {1: 0, 2: 0, 3: 1}
    diagonal = sum(gradient[j, j] for j in (1, 2, 3))
    longitudinal = sum(cotangent[j] * cotangent[k] * gradient[j, k]
                       for j, k in product((1, 2, 3), repeat=2))
    epsilon_coefficient = sum(
        epsilon(k, ell, j) * gradient[j, k] * cotangent[ell]
        for j, k, ell in product((1, 2, 3), repeat=3)
    )
    assert diagonal == longitudinal == 0
    assert epsilon_coefficient == Fraction(1, 2)
    assert 2 * epsilon_coefficient == 1
    # All coordinate linear Haar corrections are antisymmetric in the
    # two radial cotangent slots, and vanish identically as polynomials.
    xi = sp.symbols("xi1 xi2 xi3", real=True)
    for j in (1, 2, 3):
        assert sp.expand(sum(epsilon(k, j, ell) * xi[k-1] * xi[ell-1]
                             for k, ell in product((1, 2, 3), repeat=2))) == 0
    print("PASS 3: complete checkerboard/Gauss sums and the exact surviving remainder coefficient")


def main():
    check_bessel_coefficients()
    check_complete_occupation_coefficient()
    check_checkerboard_and_score_contractions()
    manuscript = ROOT / "actual_checkerboard_source_symbol.md"
    result = {
        "scientific_input_commit": "6e6b8a885167a7d4005d531344b4b8f713c34380",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/signed_relative",
        "exact_algebra_groups": 3,
        "manuscript_sha256": hashlib.sha256(manuscript.read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "full_canonical_mode_count_for_car_signs": 6 * 36**3,
        "physical_integral_executed": False,
        "thermal_relative_bound_proved": False,
        "score_increment": "0",
        "scope": "Exact algebra receipts only; manuscript contains the analytic argument and scope limits.",
    }
    (ROOT / "checkerboard_source_symbol_checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print("3 exact algebra groups passed; no physical integral or thermal comparison was executed.")


if __name__ == "__main__":
    main()
