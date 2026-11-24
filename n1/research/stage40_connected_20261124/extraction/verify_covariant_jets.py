"""Exact clover-jet normalization for the complete 21-pair extraction.

Human operator: Li Botao. AI author: GPT-6 Astra Pro, extraction agent.
The radial links are coefficient probes, not a restricted physical field.
This finite check does not prove the remaining compact analytic estimate.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


planes = tuple(combinations(range(4), 2))
plane_index = {plane: index for index, plane in enumerate(planes)}
pairs = tuple(combinations_with_replacement(range(6), 2))


def edge_angle(start, direction):
    """Six coefficients of sum_nu t_(nu,mu) r_nu / 2."""
    coefficients = [Fraction(0) for _ in planes]
    for coordinate in range(4):
        if coordinate == direction:
            continue
        pair = tuple(sorted((coordinate, direction)))
        orientation = 1 if coordinate < direction else -1
        coefficients[plane_index[pair]] += Fraction(
            orientation * start[coordinate], 2
        )
    return coefficients


def loop_angle(steps):
    vertex = [0, 0, 0, 0]
    total = [Fraction(0) for _ in planes]
    for direction, orientation in steps:
        start = vertex.copy()
        if orientation == -1:
            start[direction] -= 1
        angle = edge_angle(start, direction)
        total = [value + orientation * increment
                 for value, increment in zip(total, angle)]
        vertex[direction] += orientation
    assert vertex == [0, 0, 0, 0]
    return total


clover_linear = []
loop_records = []
for plane_number, (mu, nu) in enumerate(planes):
    loops = (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )
    angles = [loop_angle(steps) for steps in loops]
    expected = [Fraction(int(index == plane_number)) for index in range(6)]
    assert all(angle == expected for angle in angles)
    # F=(1/8) sum(U-U^-1); each linear difference is 2 T angle.
    linear = [sum(angle[index] for angle in angles) / 4 for index in range(6)]
    assert linear == expected
    clover_linear.append(linear)
    loop_records.append({
        "plane": list((mu, nu)),
        "four_exact_loop_angles": [[str(value) for value in angle]
                                   for angle in angles],
    })


jet_matrix = [[Fraction(0) for _ in pairs] for _ in pairs]
pair_index = {pair: index for index, pair in enumerate(pairs)}
for column, (first, second) in enumerate(pairs):
    for left in range(6):
        for right in range(6):
            monomial = tuple(sorted((left, right)))
            jet_matrix[pair_index[monomial]][column] += (
                -Fraction(1, 2)
                * clover_linear[first][left]
                * clover_linear[second][right]
            )

for row, plane_pair in enumerate(pairs):
    equal_plane_factor = 1 + int(plane_pair[0] == plane_pair[1])
    for column in range(21):
        expected = -Fraction(int(row == column), 2)
        assert jet_matrix[row][column] == expected
        raw_second_derivative = equal_plane_factor * jet_matrix[row][column]
        extraction = -Fraction(2, equal_plane_factor) * raw_second_derivative
        assert extraction == int(row == column)

assert Fraction(24 * 6, 2) == 72
assert Fraction(216 * 40, 2) == 4320
assert Fraction(1250, 8) == Fraction(625, 4)
assert 81 * 36 == 2916

certificate = {
    "author": "GPT-6 Astra Pro, extraction agent",
    "human_operator": "Li Botao",
    "arithmetic": "fractions.Fraction; no floating-point arithmetic",
    "planes": [list(plane) for plane in planes],
    "clover_loops_checked": 24,
    "curvature_pair_coefficients_checked": 21,
    "complete_jet_matrix": [[str(value) for value in row] for row in jet_matrix],
    "jet_matrix_determinant": str((-Fraction(1, 2)) ** 21),
    "coefficient_inverse_diagonal": "-2",
    "raw_hessian_extraction": "-2/(1+delta_pq)",
    "all_extraction_identities_exact": True,
    "clover_loop_records": loop_records,
    "scope": (
        "Exact finite clover coefficient calculation for all six planes and "
        "all twenty-one pairs. These are local coefficient probes on the "
        "unchanged full field theory. No compact gauge integration or "
        "complete C13 analytic bound is certified by this script."
    ),
}
destination = Path(__file__).with_name("covariant_jets_certificate.json")
destination.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
print(json.dumps({
    "clover_loops_checked": 24,
    "curvature_pair_coefficients_checked": 21,
    "jet_matrix_determinant": certificate["jet_matrix_determinant"],
    "all_extraction_identities_exact": True,
    "certificate": str(destination),
}, indent=2))
