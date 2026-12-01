#!/usr/bin/env python3
"""Exact tail controls and full 4D free Wilson trace-moment controls.

The physical theorem uses the centered ratio-three block and its imported
all-compact gap. The finite matrix control below instead uses Q=I, m=a=1
on the complete 4^4 torus. It checks the general winding identity without
claiming to certify the analytic ratio-three application. All four spinor
and three adjoint-color coordinates are counted; no field sector is removed.
Only integer and rational arithmetic in Q(sqrt(2)) is used.
"""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def add(left, right):
    return (left[0] + right[0], left[1] + right[1])


def scale(number, value):
    return (number * value[0], number * value[1])


def multiply(left, right):
    return (left[0] * right[0] + 2 * left[1] * right[1],
            left[0] * right[1] + left[1] * right[0])


def nonnegative(value):
    a, b = value
    if b == 0:
        return a >= 0
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    if a >= 0:
        return a * a >= 2 * b * b
    return 2 * b * b >= a * a


ZERO = (Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0))


def normal_square_moments(antiperiodic_direction):
    """Trace (I-M^dagger M/100)^n, all 12*4^4 coordinates.

    The exact full-spinor Clifford identity is
      M^dagger M = [(6-sum cos p)^2+sum sin^2 p] I_4 I_3
                  = [40-12 sum cos p+2 sum_(i<j) cos p_i cos p_j] I.
    Each of the 256 momenta is kept. An AP direction has cosine values
    sqrt(2)/2,-sqrt(2)/2,-sqrt(2)/2,sqrt(2)/2. There is no quadrature.
    """
    periodic = [ONE, ZERO, scale(-1, ONE), ZERO]
    antiperiodic = [(Fraction(0), Fraction(sign, 2))
                    for sign in (1, -1, -1, 1)]
    choices = [antiperiodic if mu == antiperiodic_direction else periodic
               for mu in range(4)]
    totals = [ZERO for _ in range(7)]
    for cosine in product(*choices):
        value = scale(40, ONE)
        for entry in cosine:
            value = add(value, scale(-12, entry))
        for i, j in combinations(range(4), 2):
            value = add(value, scale(2, multiply(cosine[i], cosine[j])))
        contraction = add(ONE, scale(Fraction(-1, 100), value))
        assert nonnegative(contraction)
        assert nonnegative(add(scale(Fraction(24, 25), ONE),
                               scale(-1, contraction)))
        power = ONE
        for n in range(7):
            totals[n] = add(totals[n], scale(12, power))
            power = multiply(power, contraction)
    assert all(value[1] == 0 for value in totals)
    return [value[0] for value in totals]


def tail_controls():
    checks = 0
    for q in (Fraction(1, 2), Fraction(2, 3), Fraction(24, 25),
              Fraction(236195, 236196)):
        for p in range(1, 13):
            first = q ** (p - 1) / (1 - q)
            first_head = sum(q ** (n - 1) for n in range(p, p + 20))
            assert first == first_head + q ** (p + 19) / (1 - q)
            start = max(p, 2)
            second = ((start - 1) * q ** (start - 2) / (1 - q)
                      + q ** (start - 1) / (1 - q) ** 2)
            second_head = sum((n - 1) * q ** (n - 2)
                              for n in range(start, start + 20))
            end = start + 20
            second_tail = ((end - 1) * q ** (end - 2) / (1 - q)
                           + q ** (end - 1) / (1 - q) ** 2)
            assert second == second_head + second_tail
            scalar_head = sum(q ** n / n for n in range(p, p + 20))
            assert scalar_head < q ** p / (p * (1 - q))
            checks += 3
    # The real gauge derivative constants in (10)-(11) at m=0,a=1.
    assert Fraction(2 * (8 + 8), 9) == Fraction(32, 9)
    assert (Fraction(2 * (8 + 64), 9)
            + Fraction(2 * (8 + 8) ** 2, 9 ** 2)) == Fraction(1808, 81)
    assert 1 - Fraction(1, 54) ** 2 / 9 ** 2 == Fraction(236195, 236196)
    return checks + 3


def certificate():
    moments = {str(direction): normal_square_moments(direction)
               for direction in (None, 0, 1, 2, 3)}
    periodic = moments["None"]
    thermal = moments["0"]
    assert periodic[0] == thermal[0] == 3072
    # The universal range-one threshold is ceil(4/2)=2. This particular
    # Wilson kernel has extra short-word cancellations, which are retained.
    assert periodic[1] == thermal[1]
    assert periodic[2] == thermal[2]
    assert periodic[3] == thermal[3]
    assert periodic[4] != thermal[4]
    for direction in (1, 2, 3):
        assert moments[str(direction)] == thermal
    differences = [thermal[n] - periodic[n] for n in range(7)]
    for n in range(1, 7):
        assert abs(differences[n]) <= 2 * 3072 * Fraction(24, 25) ** n
    return {
        "claim": "exact finite controls; analytic winding theorem is in the note",
        "arithmetic": "integers and fractions in Q(sqrt(2)); no floating point",
        "full_lattice": {
            "periods": [4, 4, 4, 4],
            "sites": 256,
            "spinor_coordinates_per_site": 4,
            "adjoint_color_coordinates_per_site": 3,
            "total_coordinates": 3072,
            "m": 1, "a": 1, "Q": "identity finite-range control only",
            "upper_operator_bound": 10, "gap": 2,
            "contraction_bound": "24/25",
            "all_momenta_per_sign_structure": 256,
            "sign_structures": 5,
        },
        "normal_square_trace_moments_orders_0_through_6": {
            key: [str(value) for value in row]
            for key, row in moments.items()
        },
        "thermal_minus_periodic": [str(value) for value in differences],
        "negative_control": {
            "claim_rejected": "equality of all trace moments across spin structures",
            "first_nonzero_order_in_this_control": 4,
            "exact_difference": str(differences[4]),
        },
        "exact_tail_and_constant_checks": tail_controls(),
        "actual_ratio_three_bare_constants": {
            "m": 0, "a": 1, "gap": "1/54", "upper_operator_bound": 9,
            "contraction_bound": "236195/236196",
            "normal_square_path_length_bound": 16,
            "local_scalar_prefactor": 6,
            "first_T_derivative_coefficient": "32/9",
            "second_T_derivative_coefficient": "1808/81",
        },
        "excluded_claims": [
            "No finite computation proves the all-compact ratio-three gap.",
            "No interacting generated-operator admission or source bound.",
            "No restoration of unit fine translations of a fixed centered block.",
            "No Lean or external human verification.",
        ],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = certificate()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).with_name("thermal_winding_certificate.json")
    if args.check:
        if not path.exists() or path.read_text() != encoded:
            raise SystemExit("FAIL: certificate is missing or differs")
    else:
        path.write_text(encoded)
    print("PASS: 1280 complete momentum blocks, 3072 coordinates per sign structure")
    print("PASS: exact winding cancellation, all 4 thermal-axis transforms, nonzero order-4 control")
    print("PASS: 147 exact tail/constant checks; no floating point")
    print("Thermal minus periodic fourth moment = "
          + result["negative_control"]["exact_difference"])


if __name__ == "__main__":
    main()
