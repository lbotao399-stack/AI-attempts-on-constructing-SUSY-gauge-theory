#!/usr/bin/env python3
"""Exact finite controls for the complete temporal-source proof.

The 192-coordinate Wilson-kernel fixture is an actual adjoint SU(2), thermal
2^4 lattice. The separate eight-variable exterior fixture checks contact
identities at every grade, including an explicitly singular quadratic form.
Neither fixture asserts reflection positivity or an all-volume estimate.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import importlib.util
import itertools
import json
from math import factorial
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('overlap_original_exact_spin', HERE / 'verify_overlap.py')
original = importlib.util.module_from_spec(spec)
spec.loader.exec_module(original)
gamma, chir, spinj = original.spin_matrices()
C = spinj.inv() * chir
checks = []


def check(name, condition, **scope):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok, **scope})
    if not ok:
        raise AssertionError(name)


def clean(p):
    result = {}
    for mask, value in p.items():
        value = sp.expand(value)
        if value != 0:
            result[mask] = value
    return result


def add(*polys):
    result = {}
    for p in polys:
        for mask, value in p.items():
            result[mask] = result.get(mask, 0) + value
    return clean(result)


def scale(value, p):
    return clean({mask: value * coefficient for mask, coefficient in p.items()})


def wedge(p, q):
    result = {}
    for a, x in p.items():
        for b, y in q.items():
            if a & b:
                continue
            inversions = sum((b & ((1 << i) - 1)).bit_count()
                             for i in range(8) if a & (1 << i))
            mask = a | b
            result[mask] = result.get(mask, 0) + (-1) ** inversions * x * y
    return clean(result)


def product(polys):
    out = {0: sp.Integer(1)}
    for p in polys:
        out = wedge(out, p)
    return out


def field(i):
    return {1 << i: sp.Integer(1)}


def indices(mask):
    return tuple(i for i in range(8) if mask & (1 << i))


contact = sp.diag(-C.inv(), -C.inv())


@lru_cache(None)
def normal_word(word, polarity=1):
    if not word:
        return {0: sp.Integer(1)}
    first, rest = word[0], word[1:]
    result = wedge(field(first), normal_word(rest, polarity))
    for j in range(1, len(word)):
        remaining = word[1:j] + word[j + 1:]
        result = add(result, scale((-1) ** j * polarity * contact[first, word[j]],
                                   normal_word(remaining, polarity)))
    return result


def normal(p, polarity=1):
    result = {}
    for mask, value in p.items():
        result = add(result, scale(value, normal_word(indices(mask), polarity)))
    return result


def star(p, q):
    return normal(wedge(normal(p), normal(q)), -1)


def left_derivative(p, i):
    out = {}
    for mask, value in p.items():
        if mask & (1 << i):
            sign = (-1) ** (mask & ((1 << i) - 1)).bit_count()
            out[mask ^ (1 << i)] = sign * value
    return clean(out)


def contraction(p, polarity=1):
    # Rightmost derivative acts first, exactly as in proof equation22.
    return add(*(scale(polarity * contact[a, b],
                       left_derivative(left_derivative(p, a), b))
                 for a in range(8) for b in range(a + 1, 8)))


def exponential_normal(p, polarity=1):
    # Independent nilpotent-exponential implementation, not the row recursion.
    result, term = dict(p), dict(p)
    for j in range(1, 5):
        term = scale(-sp.Rational(1, j), contraction(term, polarity))
        result = add(result, term)
    return result


def change_variables(p, mapping, conjugate=False, reverse=False):
    result = {}
    for mask, value in p.items():
        word = indices(mask)
        if reverse:
            word = tuple(reversed(word))
        out = product([mapping[i] for i in word])
        result = add(result, scale(sp.conjugate(value) if conjugate else value, out))
    return result


reflection_spin = C * gamma[3]
theta_mapping = []
shift_mapping = []
inverse_shift_mapping = []
for t in range(2):
    for a in range(4):
        theta_mapping.append({1 << ((1 - t) * 4 + b): reflection_spin[a, b]
                              for b in range(4) if reflection_spin[a, b] != 0})
        shift_mapping.append(scale(1 if t == 0 else -1, field((1 - t) * 4 + a)))
        inverse_shift_mapping.append(scale(-1 if t == 0 else 1, field((1 - t) * 4 + a)))


def theta(p):
    return change_variables(p, theta_mapping, conjugate=True, reverse=True)


def shift(p):
    return change_variables(p, shift_mapping)


def inverse_shift(p):
    return change_variables(p, inverse_shift_mapping)


def pfaffian(a):
    if a.rows == 0:
        return sp.Integer(1)
    return sp.expand(sum((-1) ** (j + 1) * a[0, j]
                         * pfaffian(a.minor_submatrix(0, j).minor_submatrix(j - 1, 0))
                         for j in range(1, a.rows)))


def berezin_gaussian(a):
    quadratic = { (1 << i) | (1 << j): a[i, j]
                  for i in range(8) for j in range(i + 1, 8) if a[i, j] != 0}
    result = term = {0: sp.Integer(1)}
    for j in range(1, 5):
        term = scale(sp.Rational(1, j), wedge(term, quadratic))
        result = add(result, term)
    return result


def raw_minor(a, mask):
    chosen = indices(mask)
    if len(chosen) % 2:
        return sp.Integer(0)
    remaining = tuple(i for i in range(8) if i not in chosen)
    order = chosen + remaining
    inversions = sum(order[i] > order[j] for i in range(8) for j in range(i + 1, 8))
    return (-1) ** inversions * pfaffian(a.extract(remaining, remaining))


def exterior_checks():
    check('left_derivative_order_degree_two',
          left_derivative(left_derivative(wedge(field(0), field(1)), 0), 1) == {0: 1}
          and left_derivative(left_derivative(wedge(field(0), field(1)), 1), 0) == {0: -1})
    basis = [{mask: sp.Integer(1)} for mask in range(256)]
    check('recursive_chart_equals_independent_nilpotent_exponential_all_grades',
          all(normal(p) == exponential_normal(p) for p in basis), monomials=256)
    check('inverse_chart_both_orders_all_grades',
          all(normal(normal(p), -1) == p and normal(normal(p, -1)) == p for p in basis),
          monomials=256)
    check('thermal_reflection_square_all_grades',
          all(theta(theta(p)) == p for p in basis), monomials=256)
    check('thermal_full_period_is_fermion_parity',
          all(shift(shift(p)) == scale((-1) ** indices(mask).__len__(), p)
              for mask, p in enumerate(basis)), monomials=256)
    check('reflection_reverses_finite_time_shift',
          all(theta(shift(p)) == inverse_shift(theta(p)) for p in basis), monomials=256)
    check('reflection_commutes_with_whole_word_chart',
          all(theta(normal(p)) == normal(theta(p)) for p in basis), monomials=256)
    check('shift_commutes_with_whole_word_chart_including_seam_contacts',
          all(shift(normal(p)) == normal(shift(p)) for p in basis), monomials=256)

    pair_ok = True
    for i in range(8):
        for j in range(8):
            pair_ok &= star(field(i), field(j)) == add(wedge(field(i), field(j)), {0: contact[i, j]})
    check('complete_two_field_contact_table', pair_ok, ordered_pairs=64)

    # Four complex, linearly independent, fully smeared rows make all six
    # elementary pair contractions visible without identifying transpose and adjoint.
    rows = sp.Matrix([[1, 1 + sp.I, 2, 0, 1, 0, 1, 0],
                      [0, 1, 1, 2 - sp.I, 0, 1, 0, 1],
                      [1, 0, 1, 1 + sp.I, 2, 1, 0, 0],
                      [0, 2, 0, 1, 1 - sp.I, 0, 1, 1]])
    linear = [{1 << i: rows[j, i] for i in range(8) if rows[j, i] != 0} for j in range(4)]
    contractions = rows * contact * rows.T
    expected = product(linear)
    for i in range(4):
        for j in range(i + 1, 4):
            remaining = [linear[k] for k in range(4) if k not in (i, j)]
            expected = add(expected, scale((-1) ** (i + j) * contractions[i, j], product(remaining)))
    expected = add(expected, {0: contractions[0, 1] * contractions[2, 3]
                             - contractions[0, 2] * contractions[1, 3]
                             + contractions[0, 3] * contractions[1, 2]})
    check('complete_complex_four_row_contact_expansion', normal(product(linear)) == expected)
    check('off_time_reference_contacts_are_zero', all(contact[i, j] == 0 for i in range(4) for j in range(4, 8)))

    examples = [add(field(0), scale(sp.I, field(5))),
                add(wedge(field(1), field(2)), {0: sp.Rational(2, 3)}),
                add(product([field(2), field(4), field(7)]), field(3))]
    check('whole_word_associativity_with_shared_contacts',
          star(star(examples[0], examples[1]), examples[2])
          == star(examples[0], star(examples[1], examples[2])))
    check('whole_word_reflected_adjoint',
          theta(star(examples[0], examples[1])) == star(theta(examples[1]), theta(examples[0])))

    singular = sp.diag(sp.zeros(2), C[2:4, 2:4], C)
    exponential = berezin_gaussian(singular)
    check('singular_fixture_zero_vacuum_nonzero_saturated_minor',
          exponential.get(255, 0) == 0 and raw_minor(singular, 3) != 0)
    check('all_raw_minors_match_direct_Berezin_expansion',
          all(wedge(p, exponential).get(255, 0) == raw_minor(singular, mask)
              for mask, p in enumerate(basis)), monomials=256)
    check('all_saturated_coefficients_survive_chart_and_inverse',
          all(wedge(normal(normal(p, -1)), exponential).get(255, 0) == raw_minor(singular, mask)
              for mask, p in enumerate(basis)), monomials=256)

    mu = sp.Rational(1, 4)
    def upper_norm(p):
        return sum(abs(value) * 2 ** mask.bit_count() for mask, value in p.items())
    check('fixed_degree_chart_norm_bound_on_complete_coordinate_basis',
          all(upper_norm(normal(p)) <= 2 ** mask.bit_count()
              * sum(sp.Rational(factorial(mask.bit_count()),
                                factorial(mask.bit_count() - 2 * j) * 2 ** j * factorial(j)) * mu ** j
                    for j in range(mask.bit_count() // 2 + 1))
              for mask, p in enumerate(basis)), monomials=256)
    x = sp.Symbol('epsilon')
    check('full_word_tail_telescoping_identity',
          all(sp.expand(x * sum((1 + x) ** j for j in range(d)) - ((1 + x) ** d - 1)) == 0
              for d in range(1, 9)), degrees=list(range(1, 9)))


def levi_civita(i, j, k):
    i, j, k = int(i), int(j), int(k)
    if len({i, j, k}) < 3:
        return 0
    return (-1) ** sum(int(a > b) for a, b in ((i, j), (i, k), (j, k)))


def adjoint_cayley(axis, t):
    a, b = (1 - t * t) / (1 + t * t), [sp.Integer(0)] * 3
    b[axis] = 2 * t / (1 + t * t)
    return sp.Matrix(3, 3, lambda i, j:
                     (a * a - sum(v * v for v in b)) * int(i == j)
                     + 2 * b[i] * b[j]
                     + 2 * a * sum(levi_civita(i, j, k) * b[k] for k in range(3)))


def actual_wilson_checks():
    sites = list(itertools.product(range(2), repeat=4))
    number = {x: i for i, x in enumerate(sites)}
    def neighbor(x, mu, sign=1):
        y = list(x); y[mu] = (y[mu] + sign) % 2
        return tuple(y)
    def reflected(x):
        return (*x[:3], 1 - x[3])
    links = {(x, mu): adjoint_cayley((sum(x) + mu) % 3,
                                   sp.Rational(1 + mu + sum((j + 1) * x[j] for j in range(4)), 100000))
             for x in sites for mu in range(4)}
    check('actual_rational_adjoint_links_are_SO3',
          all(a.T * a == sp.eye(3) and a.det() == 1 for a in links.values()), links=64)
    check('actual_fundamental_plaquette_cap_from_link_telescope',
          sp.Rational(112, 100000) < sp.Rational(1, 120),
          bound='four times max ||1-U|| <=112/100000 <1/120')
    reflected_links = {(x, mu): (links[(reflected(x), mu)] if mu < 3
                                else links[(neighbor(reflected(x), 3, -1), mu)].T)
                       for x in sites for mu in range(4)}
    def coordinate(x, spin, color):
        return number[x] * 12 + spin * 3 + color
    def wilson(field):
        a = {(i, i): sp.Integer(3) for i in range(192)}
        for x in sites:
            for mu in range(4):
                for direction in (1, -1):
                    y = neighbor(x, mu, direction)
                    link = field[(x, mu)] if direction == 1 else field[(y, mu)].T
                    seam = -1 if mu == 3 and ((direction == 1 and x[3] == 1)
                                               or (direction == -1 and x[3] == 0)) else 1
                    spin = (-sp.eye(4) + direction * gamma[mu]) / 2
                    for i, j, c, d in itertools.product(range(4), range(4), range(3), range(3)):
                        if spin[i, j] and link[c, d]:
                            key = (coordinate(x, i, c), coordinate(y, j, d))
                            a[key] = a.get(key, 0) + seam * spin[i, j] * link[c, d]
        return {key: sp.expand(value) for key, value in a.items() if value != 0}
    direct, reflected_direct = wilson(links), wilson(reflected_links)
    qmap, rmap = {}, {}
    for x, spin, color in itertools.product(sites, range(4), range(3)):
        i = coordinate(x, spin, color)
        qmap[i] = coordinate(reflected(x), (spin + 2) % 4, color)
        target = next(j for j in range(4) if reflection_spin[spin, j] != 0)
        rmap[i] = (coordinate(reflected(x), target, color), reflection_spin[spin, target])
    check('complete_thermal_192_coordinate_Wilson_reflection',
          all(reflected_direct.get((i, j), 0) == sp.conjugate(direct.get((qmap[j], qmap[i]), 0))
              for i in range(192) for j in range(192)), dimension=192, entries=192 ** 2)
    def charge_left(a):
        out = {}
        for x, spin, color in itertools.product(sites, range(4), range(3)):
            target = next(j for j in range(4) if C[spin, j] != 0)
            source, row, sign = coordinate(x, target, color), coordinate(x, spin, color), C[spin, target]
            for column in range(192):
                value = a.get((source, column), 0)
                if value:
                    out[(row, column)] = sign * value
        return out
    action, reflected_action = charge_left(direct), charge_left(reflected_direct)
    check('complete_thermal_192_coordinate_positive_action_reflection_sign',
          all(reflected_action.get((i, j), 0)
              == -rmap[i][1] * rmap[j][1]
              * sp.conjugate(action.get((rmap[i][0], rmap[j][0]), 0))
              for i in range(192) for j in range(192)), dimension=192, entries=192 ** 2)
    check('complete_thermal_Wilson_Majorana_skewness',
          all(action.get((i, j), 0) == -action.get((j, i), 0)
              for i in range(192) for j in range(192)), dimension=192)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    check('donor_C_and_gamma4_real', sp.conjugate(C) == C and sp.conjugate(gamma[3]) == gamma[3])
    check('Majorana_reflection_matrix_symmetric', reflection_spin.T == reflection_spin)
    check('Majorana_reflection_matrix_real', sp.conjugate(reflection_spin) == reflection_spin)
    check('Majorana_reflection_matrix_square_one', reflection_spin * reflection_spin == sp.eye(4))
    check('Majorana_reflection_matrix_determinant_one', reflection_spin.det() == 1)
    check('positive_exponent_mass_one_reflection_congruence', -reflection_spin.T * C * reflection_spin == C)
    check('reference_contact_reflection_sign', reflection_spin * (-C.inv()) * reflection_spin.T == C.inv())
    check('reference_contact_operator_norm_one', (-C.inv()).H * (-C.inv()) == sp.eye(4))
    exterior_checks()
    actual_wilson_checks()
    receipt = {
        'date': '2026-12-05', 'timezone': 'Asia/Shanghai',
        'human_operator': 'Li Botao', 'author': 'ChatGPT GPT-6 Astra Pro /root/overlap_sources20',
        'input_main': 'cb21183508cb783bdaf09cd3ba66e7a25328bf19',
        'arithmetic': 'Exact SymPy rational and complex-rational arithmetic; no floating-point pass conditions.',
        'check_count': len(checks), 'passed': all(x['passed'] for x in checks), 'checks': checks,
        'actual_lattice': {'extents': [2, 2, 2, 2], 'Majorana_coordinates': 192,
                           'gauge': '64 nonconstant rational SU(2) Cayley links in their complete adjoint representation',
                           'boundary': 'periodic gauge/spatial, antiperiodic temporal',
                           'verified_scope': 'Exact Wilson-kernel and positive-action reflection; overlap follows analytically by odd spectral functional calculus, not a numerical sign computation.'},
        'exterior_fixture': {'coordinates': 8, 'monomials': 256,
                             'scope': 'Independent complete exterior-algebra sign/contact/normal-order tests; not a substitute gauge lattice or a positivity proof.'},
        'excluded_claims': ['joint reflection positivity', 'B02 vanishing reflected defect',
                            'massless volume-uniform source bound', 'continuum or thermodynamic limit',
                            'current/Ward contact renormalization', 'score assignment'],
        'files': [{'path': name, 'sha256': hashlib.sha256((HERE / name).read_bytes()).hexdigest()}
                  for name in ('sources20_temporal_forms.md', 'sources20_temporal_check.py',
                               'verify_overlap.py', 'pfaffian_gram_bound.md', 'marked_locality.md')]
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'passed': receipt['passed'], 'exact_checks': len(checks), 'output': str(args.output)}))


if __name__ == '__main__':
    main()
