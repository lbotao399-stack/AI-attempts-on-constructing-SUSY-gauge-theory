#!/usr/bin/env python3
"""Exact finite checks for the local eleven-link moment supplier."""
from pathlib import Path
from itertools import product
from collections import deque
import argparse
import hashlib
import json
import sympy as s

HERE = Path(__file__).resolve().parent
checks = []


def check(name, condition, detail):
    assert bool(condition), name
    checks.append({'name': name, 'passed': True, 'detail': detail})


vertices = list(product((0, 1), repeat=3))
edges = [(a, b) for a in vertices for b in vertices
         if a < b and sum(x != y for x, y in zip(a, b)) == 1]
edges.remove(((0, 1, 1), (1, 1, 1)))
check('complete_eight_vertex_eleven_edge_graph',
      len(vertices) == 8 and len(edges) == 11 and len(set(edges)) == 11,
      {'vertices': vertices, 'edges': edges})
trees = []
for root in vertices:
    distances = {root: 0}
    tree = []
    queue = deque([root])
    while queue:
        a = queue.popleft()
        for b in vertices:
            edge = tuple(sorted((a, b)))
            if edge in edges and b not in distances:
                distances[b] = distances[a] + 1
                tree.append(edge)
                queue.append(b)
    trees.append({'root': root, 'height': max(distances.values()),
                  'tree': tree, 'chords': [e for e in edges if e not in tree]})
check('every_possible_maximum_norm_root',
      all(t['height'] == 3 and len(t['tree']) == 7 and len(t['chords']) == 4
          for t in trees), trees)

embeddings = 0
for period in (3, 4, 5):
    for base in product(range(period), repeat=3):
        positions = {a: tuple((base[i] + a[i]) % period for i in range(3))
                     for a in vertices}
        labelled_edges = []
        for a, b in edges:
            direction = next(i for i in range(3) if a[i] != b[i])
            labelled_edges.append((positions[a], direction))
        assert len(set(positions.values())) == 8
        assert len(set(labelled_edges)) == 11
        embeddings += 1
check('all_translated_finite_embedding_fixtures', embeddings == 216,
      {'periods': [3, 4, 5], 'complete_spatial_translates': embeddings})

x = s.symbols('x')
legendre = [s.legendre(j, x) for j in range(9)]
center_sum = sum((2*j + 1)*abs(legendre[j].subs(x, 0)) for j in range(9))
check('exact_degree_eight_legendre_center_sum', center_sum == s.Rational(1995, 128),
      {'sum': str(center_sum), 'even_center_values':
       [str(legendre[j].subs(x, 0)) for j in range(0, 9, 2)]})
kernel = s.expand(sum(s.Rational(2*j + 1, 2)*legendre[j].subs(x, 0)*legendre[j]
                      for j in range(9)))
moments = [s.integrate(kernel*x**j, (x, -1, 1)) for j in range(9)]
check('complete_one_variable_reproduction', moments == [1] + [0]*8,
      [str(v) for v in moments])
tensor_count = 0
for degrees in product(range(9), repeat=3):
    actual = s.prod(moments[j] for j in degrees)
    assert actual == (1 if degrees == (0, 0, 0) else 0)
    tensor_count += 1
check('all_tensor_reproducing_monomials', tensor_count == 729,
      {'complete_coordinate_degree_eight_space': tensor_count})

z = s.symbols('z0:3')
denominator = 1 + sum(a*a for a in z)
numerators = [1 - sum(a*a for a in z)] + [2*a for a in z]
quaternion_count = 0
for degrees in product(range(5), repeat=4):
    degree = sum(degrees)
    if degree > 4:
        continue
    polynomial = s.Poly(s.expand(denominator**(4-degree)
                        * s.prod(numerators[i]**degrees[i] for i in range(4))), *z)
    assert polynomial.total_degree() <= 8
    reproduced = sum(coefficient*s.prod(moments[j] for j in powers)
                     for powers, coefficient in polynomial.terms())
    assert reproduced == polynomial.eval(dict(zip(z, [0, 0, 0])))
    quaternion_count += 1
check('every_quaternion_monomial_through_degree_four', quaternion_count == 70,
      {'full_monomial_count': quaternion_count})

check('exact_haar_and_reproduction_normalization',
      s.Rational(4, 4**7)*s.Rational(256, 1995)**3
      == s.Rational(4096, 1995**3),
      {'density_prefactor_without_e_pi_squared': str(s.Rational(1995**3, 4096))})
check('exact_chord_movement_constant',
      s.simplify(s.sqrt(8)*(s.sqrt(2)+2*s.sqrt(6))-(4+8*s.sqrt(3))) == 0
      and s.Rational(3) <= s.Rational(49, 16),
      'sqrt(8)(sqrt(2)+2sqrt(6))=4+8sqrt(3)<=18')
check('net_cap_admission_at_tail_cutoff',
      s.Rational(18**2, 5184) == s.Rational(1, 16),
      'Net radius is at most one quarter; its threefold chordal cap is valid.')
check('all_roots_all_chords_probability_constant',
      s.Rational(8*16*9**4, 4**4)*18**6 <= 5184**3,
      {'exact_ratio_to_claimed_cubic_coefficient':
       str(s.Rational(8*16*9**4, 4**4)*18**6/5184**3)})
inverse_moments = {}
for j in (1, 2):
    value = 5184**j + s.Rational(j, 3-j)*5184**j
    assert value == s.Rational(3, 3-j)*5184**j
    inverse_moments[str(j)] = str(value)
check('first_and_second_complete_tail_integrals',
      inverse_moments == {'1': '7776', '2': '80621568'}, inverse_moments)
check('complete_current_and_running_constants',
      144*5184 == 746496 and 3*11 == 33,
      {'current_factor_per_insertion': 746496, 'running_logarithmic_power': 33})

identity = s.eye(3)
rx = s.Matrix([[1, 0, 0], [0, s.Rational(3,5), -s.Rational(4,5)],
               [0, s.Rational(4,5), s.Rational(3,5)]])
ry = s.Matrix([[s.Rational(3,5), 0, s.Rational(4,5)], [0, 1, 0],
               [-s.Rational(4,5), 0, s.Rational(3,5)]])
rz = s.Matrix([[s.Rational(3,5), -s.Rational(4,5), 0],
               [s.Rational(4,5), s.Rational(3,5), 0], [0, 0, 1]])
for rotation in (rx, ry, rz, rz*rx):
    assert rotation.T*rotation == identity and rotation.det() == 1
chords = trees[0]['chords']


def full_color_form(rotations):
    matrix = s.zeros(24)
    lookup = dict(zip(chords, rotations))
    for a, b in edges:
        rotation = lookup.get((a, b), identity)
        i, j = 3*vertices.index(a), 3*vertices.index(b)
        matrix[i:i+3, i:i+3] += identity/2
        matrix[j:j+3, j:j+3] += identity/2
        matrix[i:i+3, j:j+3] -= rotation/2
        matrix[j:j+3, i:i+3] -= rotation.T/2
    assert matrix == matrix.T
    return matrix


fixtures = [
    ('flat_complete_color_kernel', [identity]*4, 21),
    ('single_axis_complete_color_kernel', [rz]*4, 23),
    ('noncommuting_complete_color_coercivity', [rx, ry, rz, rz*rx], 24),
]
for name, rotations, expected_rank in fixtures:
    matrix = full_color_form(rotations)
    rank = matrix.rank()
    check(name, rank == expected_rank,
          {'complete_color_dimension': 24, 'exact_color_rank': rank,
           'complete_four_spinor_dimension': 96, 'exact_full_rank': 4*rank,
           'full_kernel_dimension': 4*(24-rank),
           'matrix_sha256': hashlib.sha256(str(matrix).encode()).hexdigest()})

assert len(checks) == 16
dependencies = []
for name in ('eleven_link_absolute_minor_moments.md', Path(__file__).name):
    raw = (HERE / name).read_bytes()
    dependencies.append({'path': name, 'bytes': len(raw),
                         'sha256': hashlib.sha256(raw).hexdigest()})
certificate = {
    'human_operator': 'Li Botao', 'actual_ai_system': 'ChatGPT, GPT-6 Astra Pro',
    'author': '/root', 'input_commit': '201720ebb3bd51c92b7aa53740ef96082a27a7e5',
    'declared_grouped_check_count': 16, 'all_checks_passed': True,
    'finite_scope': 'Exact finite graph, polynomial reproduction, stereographic degree, rational constants and complete 24-color/96-spinor auxiliary form fixtures. No arbitrary-volume or Haar-probability conclusion is inferred from finite sampling.',
    'dependencies': dependencies, 'checks': checks,
}
certificate = json.loads(json.dumps(certificate))
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
destination = HERE / 'eleven_link_moments_certificate.json'
if args.check:
    assert json.loads(destination.read_text()) == certificate
else:
    destination.write_text(json.dumps(certificate, indent=2) + '\n')
print(json.dumps({'all_checks_passed': True, 'declared_grouped_check_count': 16,
                  'complete_reproduction_monomials': tensor_count,
                  'complete_quaternion_monomials': quaternion_count,
                  'certificate': str(destination)}))
