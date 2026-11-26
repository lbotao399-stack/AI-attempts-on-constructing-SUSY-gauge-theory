#!/usr/bin/env python3
"""Exact finite checks for physical_ward_sources.md; no floating arithmetic.

The probability bounds and full-volume contraction are analytic inputs,
not inferred from these finite quaternion/Clifford fixtures.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
ZERO = (F(0),) * 4
ONE = (F(1), F(0), F(0), F(0))
ORIGIN = (0, 0, 0, 0)
PLANES = list(itertools.combinations(range(4), 2))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def scale(t, a):
    return tuple(t * x for x in a)


def conjugate(a):
    return (a[0], -a[1], -a[2], -a[3])


def multiply(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-y*v-z*w,
            s*u+x*t+y*w-z*v,
            s*v-x*w+y*t+z*u,
            s*w+x*v-y*u+z*t)


def product(values):
    out = ONE
    for v in values:
        out = multiply(out, v)
    return out


def stereographic(seed):
    a, b, c = (seed % 3 + 1, (seed // 3) % 3 + 1,
               (seed // 9) % 3 + 1)
    n = a*a+b*b+c*c
    return (F(1-n, 1+n), F(2*a, 1+n), F(2*b, 1+n), F(2*c, 1+n))


def moved(x, direction):
    mu = abs(direction)-1
    y = list(x)
    y[mu] += 1 if direction > 0 else -1
    return tuple(y)


def leaves(mu, nu):
    m, n = mu+1, nu+1
    return ((m, n, -m, -n), (n, -m, -n, m),
            (-m, -n, m, n), (-n, m, n, -m))


def path_edges(path):
    x = ORIGIN
    edges = []
    vertices = [x]
    for direction in path:
        y = moved(x, direction)
        edge = (x if direction > 0 else y, abs(direction)-1)
        edges.append((edge, 1 if direction > 0 else -1))
        vertices.append(y)
        x = y
    assert x == ORIGIN
    return tuple(edges), tuple(vertices)


PATHS = {plane: tuple(path_edges(p)[0] for p in leaves(*plane))
         for plane in PLANES}
ALL_EDGES = sorted({e for paths in PATHS.values()
                    for path in paths for e, sign in path})
ALL_VERTICES = sorted({v for plane in PLANES for p in leaves(*plane)
                       for v in path_edges(p)[1]})
LINKS = {e: stereographic(2*i+1) for i, e in enumerate(ALL_EDGES)}
FRAMES = {v: stereographic(7*i+5) for i, v in enumerate(ALL_VERTICES)}


def field(path, links):
    return product(links[e] if sign > 0 else conjugate(links[e])
                   for e, sign in path)


def clover(paths, links):
    out = ZERO
    for path in paths:
        p = field(path, links)
        out = add(out, scale(F(1, 8), add(p, neg(conjugate(p)))))
    assert out[0] == 0
    return out


def derivative_explicit(path, links, edge, direction):
    factors = [links[e] if sign > 0 else conjugate(links[e])
               for e, sign in path]
    out = ZERO
    generator = tuple(F(1, 2) if i == direction+1 else F(0)
                      for i in range(4))
    for j, (e, sign) in enumerate(path):
        if e != edge:
            continue
        replacement = (multiply(generator, links[e]) if sign > 0
                       else neg(multiply(conjugate(links[e]), generator)))
        out = add(out, product(factors[:j]+[replacement]+factors[j+1:]))
    return out


def derivative_dual(path, links, variations):
    value, tangent = ONE, ZERO
    for e, sign in path:
        q = links[e]
        dq = variations.get(e, ZERO)
        if sign < 0:
            q, dq = conjugate(q), conjugate(dq)
        tangent = add(multiply(tangent, q), multiply(value, dq))
        value = multiply(value, q)
    return value, tangent


def clover_derivative_explicit(paths, links, edge, direction):
    out = ZERO
    for path in paths:
        dp = derivative_explicit(path, links, edge, direction)
        out = add(out, scale(F(1, 8), add(dp, neg(conjugate(dp)))))
    return out


def clover_derivative_dual(paths, links, variations):
    out = ZERO
    for path in paths:
        p, dp = derivative_dual(path, links, variations)
        out = add(out, scale(F(1, 8), add(dp, neg(conjugate(dp)))))
    return out


def rational(x):
    return sp.Rational(x.numerator, x.denominator)


I4 = sp.eye(4)
SIGMA = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.Matrix([[1, 0], [0, -1]])]
GAMMA = [sp.diag(1, 1, -1, -1)]
for sigma in SIGMA:
    GAMMA.append(sp.zeros(2).row_join(sp.I*sigma)
                 .col_join((-sp.I*sigma).row_join(sp.zeros(2))))
GAMMA5 = GAMMA[0]*GAMMA[1]*GAMMA[2]*GAMMA[3]
J = sp.Matrix([[0, 1], [-1, 0]])
CHARGE = sp.zeros(2).row_join(J).col_join(J.row_join(sp.zeros(2)))


def rotate_matrix(q):
    columns = []
    for a in range(3):
        basis = tuple(F(1) if i == a+1 else F(0) for i in range(4))
        column = multiply(multiply(q, basis), conjugate(q))[1:]
        columns.append(sp.Matrix([rational(x) for x in column]))
    return sp.Matrix.hstack(*columns)


def physical_curvatures(links):
    return {plane: sp.Matrix([rational(2*x)
                             for x in clover(paths, links)[1:]])
            for plane, paths in PATHS.items()}


def current_matrices(curvatures):
    spin_curvatures = []
    for a in range(3):
        spin_curvatures.append(sum((GAMMA[mu]*GAMMA[nu]*curvatures[(mu, nu)][a]
                                    for mu, nu in PLANES), sp.zeros(4)))
    out = [sp.Matrix.hstack(*spin_curvatures)]
    out.extend(sp.Matrix.hstack(*(f*GAMMA[mu] for f in spin_curvatures))
               for mu in range(4))
    out.append(sp.Matrix.hstack(*(sum((GAMMA[i]*curvatures[(0, i)][a]
                                       for i in range(1, 4)), sp.zeros(4))
                                  for a in range(3))))
    return out


def matrix_zero(m):
    return all(sp.expand(x) == 0 for x in m)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    counts = {}

    for q in list(LINKS.values())+list(FRAMES.values()):
        assert multiply(q, conjugate(q)) == ONE
    counts['unit_rational_quaternions'] = len(LINKS)+len(FRAMES)

    geometry = {}
    for label, planes, expected in [
        ('all_six_planes', PLANES, (56, 33, 96, F(21))),
        ('three_electric_planes', [(0, i) for i in range(1, 4)],
         (32, 21, 48, F(15, 2)))]:
        occurrence = Counter(e for plane in planes for path in PATHS[plane]
                             for e, sign in path)
        vertices = {v for plane in planes for p in leaves(*plane)
                    for v in path_edges(p)[1]}
        actual = (len(occurrence), len(vertices), sum(occurrence.values()),
                  sum((F(n, 4)**2 for n in occurrence.values()), F(0)))
        assert actual == expected
        assert max(sum(abs(t) for t in v) for v in vertices) == 2
        geometry[label] = {'links':actual[0], 'vertices':actual[1],
                           'occurrences':actual[2],
                           'weight_sum':str(F(actual[2], 4)),
                           'sum_squared_weights':str(actual[3])}

    transformed = {}
    for e in ALL_EDGES:
        x, mu = e
        y = moved(x, mu+1)
        transformed[e] = multiply(multiply(conjugate(FRAMES[x]), LINKS[e]), FRAMES[y])
    omega0 = FRAMES[ORIGIN]
    for plane in PLANES:
        assert clover(PATHS[plane], LINKS) == multiply(
            multiply(omega0, clover(PATHS[plane], transformed)), conjugate(omega0))
        for path in PATHS[plane]:
            assert field(path, LINKS) == multiply(
                multiply(omega0, field(path, transformed)), conjugate(omega0))
    counts['complete_leaf_gauge_covariance'] = 24
    counts['complete_clover_gauge_covariance'] = 6

    derivative_checks = 0
    nonzero_direction_checks = 0
    transformed_derivative_checks = 0
    for edge in ALL_EDGES:
        for direction in range(3):
            generator = tuple(F(1, 2) if i == direction+1 else F(0)
                              for i in range(4))
            variation = multiply(generator, LINKS[edge])
            x, mu = edge
            y = moved(x, mu+1)
            transformed_variation = multiply(
                multiply(conjugate(FRAMES[x]), variation), FRAMES[y])
            for plane in PLANES:
                a = clover_derivative_explicit(PATHS[plane], LINKS, edge, direction)
                b = clover_derivative_dual(PATHS[plane], LINKS, {edge:variation})
                assert a == b
                derivative_checks += 1
                nonzero_direction_checks += bool(a != ZERO)
                c = clover_derivative_dual(PATHS[plane], transformed,
                                          {edge:transformed_variation})
                assert a == multiply(multiply(omega0, c), conjugate(omega0))
                transformed_derivative_checks += 1
    counts['all_link_color_clover_directional_derivatives'] = derivative_checks
    counts['nonzero_link_color_clover_directional_derivatives'] = nonzero_direction_checks
    counts['full_transformed_directional_derivatives'] = transformed_derivative_checks

    for mu in range(4):
        for nu in range(4):
            assert GAMMA[mu]*GAMMA[nu]+GAMMA[nu]*GAMMA[mu] == (2*I4 if mu == nu else sp.zeros(4))
        assert GAMMA[mu].H*GAMMA[mu] == I4
        assert CHARGE*GAMMA[mu]*CHARGE.inv() == -GAMMA[mu].T
    assert CHARGE.T == -CHARGE and CHARGE.H*CHARGE == I4
    assert GAMMA5*GAMMA5 == I4
    counts['full_clifford_anticommutators'] = 16
    counts['full_charge_intertwiners'] = 4

    symbolic_f = sp.symbols('f01 f02 f03 f12 f13 f23', real=True)
    gamma_f = sum((value*GAMMA[mu]*GAMMA[nu]
                   for (mu, nu), value in zip(PLANES, symbolic_f)), sp.zeros(4))
    pf = symbolic_f[0]*symbolic_f[5]-symbolic_f[1]*symbolic_f[4]+symbolic_f[2]*symbolic_f[3]
    expected_bosonic = sum(v*v for v in symbolic_f)*I4-2*pf*GAMMA5
    assert matrix_zero(-gamma_f*gamma_f-expected_bosonic)
    counts['symbolic_full_bosonic_matrix_entries'] = 16
    counts['independent_curvature_monomials_per_color'] = 21

    original_f = physical_curvatures(LINKS)
    transformed_f = physical_curvatures(transformed)
    R = rotate_matrix(omega0)
    assert R.T*R == sp.eye(3) and R.det() == 1
    original_o = current_matrices(original_f)
    transformed_o = current_matrices(transformed_f)
    for old, new in zip(original_o, transformed_o):
        assert matrix_zero(old*sp.kronecker_product(R, I4)-new)
    counts['complete_current_covariance_entries'] = 6*4*12

    moving_entries = 0
    for a in range(3):
        K = sp.zeros(3)
        for b in range(3):
            for c in range(3):
                K[b, c] = sp.LeviCivita(b, a, c)
        assert K.T == -K
        dR = R*K
        assert matrix_zero(dR.T*R+R.T*dR)
        dF = {plane:K*value for plane, value in transformed_f.items()}
        for derivative, current in zip(current_matrices(dF), transformed_o):
            assert matrix_zero(derivative+current*sp.kronecker_product(K, I4))
            moving_entries += 4*12
    counts['moving_frame_complete_spinor_coefficients'] = moving_entries
    counts['moving_orthogonality_matrix_entries'] = 27

    flat_fixture = {e:ONE for e in ALL_EDGES}
    outer = ((1, 0, 0, 0), 1)
    flat_fixture[outer] = (F(3, 5), F(0), F(0), F(4, 5))
    nonflat = physical_curvatures(flat_fixture)
    for plane, value in nonflat.items():
        assert value == (sp.Matrix([0, 0, sp.Rational(2, 5)])
                         if plane == (0, 1) else sp.zeros(3, 1))
    source_matrix = current_matrices(nonflat)[0]
    bosonic = -sum((source_matrix[:,4*a:4*a+4]**2 for a in range(3)), sp.zeros(4))
    assert bosonic == sp.Rational(4, 25)*I4
    counts['complete_compact_obstruction_entries'] = 16

    for k in range(129):
        assert math.factorial(k)**2 <= math.factorial(2*k)
        assert math.factorial(k+1)*math.factorial(k) <= (k+1)*math.factorial(2*k)
    for v in range(1, 9):
        for j in range(6*v+1):
            assert math.factorial(j)*math.comb(6*v, j) == math.factorial(6*v)//math.factorial(6*v-j)
    counts['source_factorial_inequalities'] = 258
    counts['complete_mass_pair_coefficients'] = sum(6*v+1 for v in range(1, 9))

    registry = json.loads((HERE/'source_registry.json').read_text())
    source_hashes = []
    for entry in registry['sources']:
        raw = (HERE/entry['file']).read_bytes()
        blob = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        assert blob == entry['git_blob'], (entry['file'], blob, entry['git_blob'])
        source_hashes.append({**entry, 'sha256':hashlib.sha256(raw).hexdigest()})

    certificate = {
        'author':'ChatGPT, GPT-6 Astra Pro, b08_new_scope agent; Li Botao operator',
        'status':'all exact finite checks passed',
        'arithmetic':'fractions.Fraction and SymPy exact rational/complex algebra; no floating point',
        'counts':counts,
        'full_clover_geometry':geometry,
        'source_hashes':source_hashes,
        'proof_sha256':hashlib.sha256((HERE/'physical_ward_sources.md').read_bytes()).hexdigest(),
        'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'limits':[
            'The actual compact Ruelle moment is a cited analytic input, not sampled.',
            'The complete-saturation contraction is a separately authored analytic input.',
            'No physical denominator lower bound, repeated-scale domain, or B08 completion is certified.'
        ]
    }
    target = HERE/'physical_ward_sources_certificate.json'
    if args.check:
        assert json.loads(target.read_text()) == certificate, 'certificate mismatch'
    else:
        target.write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status':certificate['status'], 'counts':counts,
                      'proof_sha256':certificate['proof_sha256']}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
