"""Independent exact oriented-loop replay of the finite clover probes.

Human operator: Li Botao. AI reviewer: GPT-6 Astra Pro, quartic agent.
No NumPy rolls, SymPy matrix construction, or original flux routine is used.
The Abelian paths are coefficient probes on the unchanged full theory.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json


BASE = Path(__file__).resolve().parent
original = json.loads(
    (BASE.parent / "extraction" / "finite_cutoff_gauge_probes_certificate.json")
    .read_text()
)
planes = list(combinations(range(4), 2))
channels = list(combinations_with_replacement(range(6), 2))


def oriented_loop(root, steps, links):
    position = list(root)
    result = 0
    for direction, sign in steps:
        if sign < 0:
            position[direction] -= 1
        result += sign * links.get((tuple(position), direction), 0)
        if sign > 0:
            position[direction] += 1
    assert tuple(position) == root
    return result


def explicit_response(pattern):
    links = {(tuple(x), direction): value for x, direction, value in pattern}
    quadratic = [0] * 21
    fourth = [0] * 21
    for root in product(range(2, 7), repeat=4):
        linear = []
        cubic = []
        for mu, nu in planes:
            loops = (
                ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
                ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
                ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
                ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
            )
            fluxes = [oriented_loop(root, loop, links) for loop in loops]
            linear.append(sum(fluxes))
            cubic.append(sum(value**3 for value in fluxes))
        for number, (first, second) in enumerate(channels):
            quadratic[number] += linear[first] * linear[second]
            fourth[number] += (
                linear[first] * cubic[second] + cubic[first] * linear[second]
            )
    return quadratic, fourth


rows = []
first_theta = None
theta = [0] * 21
theta[channels.index((0, 5))] = 1
theta[channels.index((1, 4))] = -1
theta[channels.index((2, 3))] = 1
for probe in original["probes"]:
    quadratic, fourth = explicit_response(probe["links"])
    if probe["serial"] == 1:
        first_theta = sum(a * b for a, b in zip(fourth, theta))
    chosen = quadratic if probe["degree"] == 2 else fourth
    rows.append(chosen)

assert rows == original["integer_response_matrix"]
assert first_theta == -78
assert Fraction(first_theta, 768) == Fraction(-13, 128)
assert all(sum(a * b for a, b in zip(row, theta)) == 0 for row in rows[:20])

# T^2=-I/4 and T^4=I/16, with fundamental trace dimension two.
quadratic_scale = 2 * Fraction(-1, 4) / 16
fourth_scale = 2 * Fraction(1, 16) / 96
assert quadratic_scale == Fraction(-1, 32)
assert fourth_scale == Fraction(1, 768)
response = [
    [(quadratic_scale if index < 20 else fourth_scale) * value for value in row]
    for index, row in enumerate(rows)
]
inverse = [[Fraction(value) for value in row]
           for row in original["inverse_response_matrix"]]
for left, right in ((inverse, response), (response, inverse)):
    for i in range(21):
        for j in range(21):
            assert sum(left[i][k] * right[k][j] for k in range(21)) == int(i == j)

column_norms = [sum(abs(inverse[i][j]) for i in range(21)) for j in range(21)]
assert sum(column_norms[:20]) < 462
assert column_norms[20] == Fraction(384, 13)
result = {
    "reviewer": "GPT-6 Astra Pro, quartic agent",
    "human_operator": "Li Botao",
    "method": "Explicit four oriented clover loops on sparse integer links",
    "arithmetic": "Python integers and fractions.Fraction",
    "all_21_response_rows_match": True,
    "first_pattern_integer_theta_response": first_theta,
    "first_pattern_fourth_theta_coefficient": "-13/128",
    "quadratic_trace_scale": str(quadratic_scale),
    "fourth_trace_scale": str(fourth_scale),
    "both_inverse_residuals_zero": True,
    "quadratic_inverse_l1_total": str(sum(column_norms[:20])),
    "fourth_inverse_l1_total": str(column_norms[20]),
    "scope": (
        "Exact finite coefficient probe on the displayed period-nine test. "
        "No conclusion about smaller-period rank or compact analytic integration."
    ),
}
destination = BASE / "finite_cutoff_clover_independent_certificate.json"
destination.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
