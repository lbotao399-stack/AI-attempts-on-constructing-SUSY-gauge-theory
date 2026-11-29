#!/usr/bin/env python3
"""Independent exact local audit of the sibling center/Haar result.

Uses Gamma-integral moments, the dual face-subset enumeration of a cube,
and a separate geometric walk. Does not import the author's checker.
No original physical gauge integral is evaluated.
"""
import hashlib
import itertools
import json
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent
assertions = 0


def check(condition):
    global assertions
    assertions += 1
    assert bool(condition)


def same(first, second):
    if isinstance(first, s.MatrixBase):
        check(first.shape == second.shape)
        check(all(s.expand(entry) == 0 for entry in first-second))
    else:
        check(s.expand(first-second) == 0)


q = s.symbols('q_0 q_1 q_2 q_3', real=True)
pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
generators = [-s.I*x/2 for x in pauli]
holonomy = q[0]*s.eye(2)+sum((s.I*q[i+1]*pauli[i] for i in range(3)), s.zeros(2))


def integrate(polynomial):
    value = 0
    for exponents, coefficient in s.Poly(s.expand(polynomial), *q).terms():
        if any(exponent % 2 for exponent in exponents):
            continue
        # Cartesian Gaussian integral divided by its radial integral in R^4.
        moment = s.gamma(2)/s.gamma(2+s.Rational(sum(exponents), 2))
        moment *= s.prod(s.gamma(s.Rational(exponent+1, 2))/s.gamma(s.Rational(1, 2))
                         for exponent in exponents)
        value += coefficient*moment
    return s.simplify(value)


leaf = (holonomy-holonomy.H)/8
color = [-2*s.trace(generator*leaf) for generator in generators]
adjoint = s.Matrix(3, 3, lambda row, column:
                   s.expand(-2*s.trace(generators[row]*holonomy*generators[column]*holonomy.H)))
same(q[0]*leaf, (holonomy**2-holonomy.H**2)/16)
tensor = []
for a in range(3):
    same(color[a], -q[a+1]/2)
    commutator = s.Matrix(3, 3, lambda row, column:
        s.expand(-2*s.trace(generators[row]*(generators[a]*generators[column]
                                           -generators[column]*generators[a]))))
    actual = (q[0]*color[a]*adjoint).applyfunc(integrate)
    same(actual, commutator/24)
    same(actual+actual.T, s.zeros(3))
    same((color[a]*adjoint).applyfunc(integrate), s.zeros(3))
    for b in range(3):
        same(integrate(color[a]*color[b]), s.Rational(int(a == b), 16))
        same(integrate(q[0]**2*color[a]*color[b]), s.Rational(int(a == b), 96))
    tensor.append([[str(x) for x in row] for row in actual.tolist()])


def step(position, axis, sign, period):
    result = list(position)
    result[axis] = (result[axis]+sign) % period
    return tuple(result)


def face(position, first, second, period):
    edges = set()
    current = position
    for axis, sign in ((first, 1), (second, 1), (first, -1), (second, -1)):
        following = step(current, axis, sign, period)
        edges.add((current if sign == 1 else following, axis))
        current = following
    check(current == position and len(edges) == 4)
    return frozenset(edges)


origin = (0, 0, 0, 0)
cube = []
for axis in range(3):
    first, second = [i for i in range(3) if i != axis]
    for side in (0, 1):
        cube.append(face(step(origin, axis, side, 36), first, second, 36))
closed = []
for mask in range(64):
    boundary = set()
    for j in range(6):
        if mask & (1 << j):
            boundary.symmetric_difference_update(cube[j])
    if not boundary:
        closed.append(mask)
check(closed == [0, 63])
weights = s.symbols('x_0:6')
pair = (1 << 0) | (1 << 1)
constant = int(pair in closed)
linear = sum(weights[j]*int((pair ^ (1 << j)) in closed) for j in range(6))
quadratic = s.expand(sum(weights[j]*weights[k]
                      *int((pair ^ (1 << j) ^ (1 << k)) in closed)
                      for j, k in itertools.product(range(6), repeat=2))/2)
same(constant, 0)
same(linear, 0)
same(quadratic, weights[0]*weights[1])

geometry = []
for period in (36, 39, 72):
    incident = {(origin, axis) for axis in range(4)}
    incident.update((step(origin, axis, -1, period), axis) for axis in range(4))
    leaves = []
    for first, second in itertools.combinations(range(4), 2):
        for a, b in itertools.product((0, -1), repeat=2):
            base = step(step(origin, first, a, period), second, b, period)
            leaves.append(face(base, first, second, period))
    outer = set()
    for leaf_edges in leaves:
        check(len(leaf_edges & incident) == 2)
        new_outer = leaf_edges-incident
        check(len(new_outer) == 2 and not (outer & new_outer))
        outer.update(new_outer)
    check(len(leaves) == 24 and len(outer) == 48 and len(incident | outer) == 56)
    for first, second in itertools.combinations(leaves, 2):
        check(len(first & second) <= 1)
    geometry.append({'N': period, 'leaves': len(leaves), 'outer_links': len(outer),
                     'complete_local_links': len(incident | outer)})

zero = s.zeros(2)
gamma = [s.diag(1, 1, -1, -1)]+[
    zero.row_join(s.I*x).col_join((-s.I*x).row_join(zero)) for x in pauli]
all_plane_norms = sum(((gamma[first]*gamma[second])*(gamma[first]*gamma[second]).H
                      for first, second in itertools.combinations(range(4), 2)), s.zeros(4))
electric_norms = sum((gamma[i]*gamma[i].H for i in range(1, 4)), s.zeros(4))
same(all_plane_norms, 6*s.eye(4))
same(electric_norms, 3*s.eye(4))
for variance, first, second in [(s.Rational(1, 4), s.Rational(9, 2), s.Rational(9, 4)),
                                 (s.Rational(1, 24), s.Rational(3, 4), s.Rational(3, 8))]:
    same(3*variance*all_plane_norms, first*s.eye(4))
    same(3*variance*electric_norms, second*s.eye(4))

beta, cubic = s.symbols('beta cubic', nonzero=True)
same(s.diff(cubic/beta, beta), -cubic/beta**2)

proof = HERE.parent/'haar'/'exact_center_sign_and_local_haar.md'
verifier = HERE.parent/'haar'/'verify_exact_center_sign_and_local_haar.py'
result = {
    'status': 'passed', 'independent_reviewer': '/root/exact_fine_38',
    'AI_system': 'ChatGPT, GPT-6 Astra Pro',
    'independent_assertions': assertions,
    'method': 'Gamma Gaussian/radial moments and dual face-subset enumeration; no author-code import',
    'reviewed_proof_sha256': hashlib.sha256(proof.read_bytes()).hexdigest(),
    'reviewed_verifier_sha256': hashlib.sha256(verifier.read_bytes()).hexdigest(),
    'local_signed_color_tensors': tensor,
    'dual_cube_zero_boundaries': closed,
    'beta_squared_character_coefficient': str(quadratic),
    'original_clover_geometry': geometry,
    'explicit_inverse_beta_cubic_derivative_preserved': True,
    'primary_scientific_groups_added_by_review': 0,
    'physical_integrated_signed_center_evaluated': False,
    'trajectory_tuned_family_proved': False,
}
print(json.dumps(result, indent=2, sort_keys=True))
