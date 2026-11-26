"""Exact finite checks; no interacting uniformity or B08 certificate.

Uses all twelve spin/color coordinates. The proof notes retain the full
Grassmann polynomials; this checks the coefficients of their exact identities.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

import sympy as sp
from sympy.physics.matrices import msigma


def multiply(left, right):
    result = {}
    for a, va in left.items():
        for b, vb in right.items():
            if set(a).intersection(b):
                continue
            sign = (-1) ** sum(i > j for i in a for j in b)
            key = tuple(sorted(a + b))
            result[key] = result.get(key, Fraction(0)) + sign * va * vb
    return {key: value for key, value in result.items() if value}


def pfaffian(matrix):
    if not matrix:
        return Fraction(1)
    if len(matrix) % 2:
        return Fraction(0)
    answer = Fraction(0)
    for j in range(1, len(matrix)):
        rest = [i for i in range(1, len(matrix)) if i != j]
        answer += (-1) ** (j + 1) * matrix[0][j] * pfaffian(
            [[matrix[i][k] for k in rest] for i in rest]
        )
    return answer


def gaussian_mean(polynomial, covariance, mean_square):
    result = {}
    for word, value in polynomial.items():
        for size in range(0, len(word) + 1, 2):
            for selected in combinations(range(len(word)), size):
                chosen = set(selected)
                external = tuple(word[i] for i in range(len(word)) if i not in chosen)
                fine = tuple(word[i] for i in selected)
                # Move the selected fine variables to the left of every odd mean.
                sign = (-1) ** sum(i < j for i in range(len(word)) if i not in chosen for j in selected)
                coefficient = pfaffian([[covariance[i][j] for j in fine] for i in fine])
                coefficient *= mean_square ** (len(external) // 2)
                result[external] = result.get(external, Fraction(0)) + value * sign * coefficient
    return {key: value for key, value in result.items() if value}


epsilon = sp.Matrix([[0, 1], [-1, 0]])
charge = sp.BlockMatrix([[sp.zeros(2), epsilon], [epsilon, sp.zeros(2)]]).as_explicit()
full_charge = sp.kronecker_product(sp.eye(3), charge)
mass = {
    (i, j): Fraction(int(full_charge[i, j]))
    for i in range(12) for j in range(i + 1, 12)
    if full_charge[i, j]
}
quartic = multiply(mass, mass)
sigma = Fraction(121, 243)
mean_square = Fraction(1, 243)
inverse_charge = full_charge.inv()
covariance = [[sigma * int(inverse_charge[i, j]) for j in range(12)] for i in range(12)]
actual = gaussian_mean(quartic, covariance, mean_square)
expected = {key: value * mean_square ** 2 for key, value in quartic.items()}
expected.update({key: -10 * sigma * mean_square * value for key, value in mass.items()})
expected[()] = 30 * sigma ** 2
assert actual == expected
assert len(mass) == 6 and len(quartic) == 15 and len(actual) == 22
assert 81 * (-10 * sigma * mean_square) == Fraction(-1210, 729)
assert 81 * 30 * sigma ** 2 == Fraction(146410, 243)
assert 81 * mean_square ** 2 == Fraction(1, 729)

gamma = [sp.diag(1, 1, -1, -1)]
for i in (1, 2, 3):
    gamma.append(sp.BlockMatrix([[sp.zeros(2), sp.I * msigma(i)],
                                [-sp.I * msigma(i), sp.zeros(2)]]).as_explicit())
chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
mass_channels = [(sp.eye(4), ())]
for degree in (3, 4):
    for indices in combinations(range(4), degree):
        matrix = sp.eye(4)
        for index in indices:
            matrix *= gamma[index]
        mass_channels.append((matrix, indices))
reflection_checks = 0
for i in range(4):
    reflection = sp.I * chirality * gamma[i]
    assert reflection ** 2 == sp.eye(4)
    assert reflection.T * charge * reflection == charge
    assert reflection.det() == 1
    for matrix, indices in mass_channels:
        assert reflection.inv() * matrix * reflection == (-1 if i in indices else 1) * matrix
        reflection_checks += 1
assert all(any(i in indices for i in range(4)) for _, indices in mass_channels[1:])

sites = list(product(range(3), repeat=4))
root = (1, 1, 1, 1)
edges = set()
for endpoint in sites:
    position = [0, 0, 0, 0]
    for coordinate in range(4):
        while position[coordinate] < endpoint[coordinate]:
            old = tuple(position)
            position[coordinate] += 1
            edges.add(tuple(sorted((old, tuple(position)))))
assert len(edges) == 80


def reflect(site, mask):
    return tuple(2 - value if mask & (1 << i) else value for i, value in enumerate(site))


paths = {}
tree_sets = set()
maximum_length = 0
for mask in range(16):
    transformed = frozenset(tuple(sorted((reflect(a, mask), reflect(b, mask)))) for a, b in edges)
    tree_sets.add(transformed)
    adjacency = {site: [] for site in sites}
    for a, b in transformed:
        adjacency[a].append(b)
        adjacency[b].append(a)
    parents = {root: None}
    queue = deque([root])
    while queue:
        site = queue.popleft()
        for adjacent in adjacency[site]:
            if adjacent not in parents:
                parents[adjacent] = site
                queue.append(adjacent)
    assert len(parents) == 81
    for site in sites:
        path = [site]
        while path[-1] != root:
            path.append(parents[path[-1]])
        path.reverse()
        paths[mask, site] = tuple(path)
        maximum_length = max(maximum_length, len(path) - 1)
assert maximum_length == 10  # The proof deliberately uses the simpler bound twelve.
path_checks = 0
for mask in range(16):
    for site in sites:
        for coordinate in range(4):
            reflection_mask = 1 << coordinate
            transformed = tuple(reflect(point, reflection_mask) for point in paths[mask, site])
            assert transformed == paths[mask ^ reflection_mask, reflect(site, reflection_mask)]
            path_checks += 1

record = {
    "status": "exact finite identities passed; no uniform interacting or B08 claim",
    "input_commit": "a573a6a4aab8412655530317e6e4fae2dac7e617",
    "full_spin_color_dimension": 12,
    "mass_two_form_terms": len(mass),
    "complete_quartic_terms": len(quartic),
    "complete_conditional_output_terms": len(actual),
    "conditional_covariance_scalar": str(sigma),
    "conditional_mean_square": str(mean_square),
    "per_cell_quartic_response": "1/729",
    "per_cell_mass_response": "-1210/729",
    "per_cell_scalar_response": "146410/243",
    "clifford_mass_reflection_checks": reflection_checks,
    "five_nonscalar_mass_channels_are_reflection_odd": True,
    "cell_sites": len(sites),
    "tree_edges": len(edges),
    "normalized_reflection_labels": 16,
    "distinct_unrooted_reflected_trees": len(tree_sets),
    "maximum_center_path_length": maximum_length,
    "proof_path_length_upper_bound": 12,
    "complete_path_reflection_checks": path_checks,
    "no_field_coordinate_removed": True,
}
destination = Path(__file__).with_name("complete_mass_response_certificate.json")
destination.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2))
