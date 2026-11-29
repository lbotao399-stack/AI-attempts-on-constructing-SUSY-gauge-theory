#!/usr/bin/env python3
"""Exact BV signs, full minor identities and original thermal support.

The exterior-algebra fixtures verify finite algebra, not the N=36 gauge
integral.  No floating-point comparison or source truncation is used.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
GROUPS = {}


def clean(x):
    return sp.expand(x)


class Exterior:
    """Independent left exterior algebra; coefficients are commuting SymPy."""

    def __init__(self, terms=None):
        self.terms = {}
        for mask, value in (terms or {}).items():
            value = clean(value)
            if value != 0:
                self.terms[mask] = value

    @staticmethod
    def scalar(value):
        return Exterior({0: value})

    @staticmethod
    def odd(index):
        return Exterior({1 << index: sp.Integer(1)})

    def __add__(self, other):
        if not isinstance(other, Exterior):
            other = Exterior.scalar(other)
        result = dict(self.terms)
        for mask, value in other.terms.items():
            result[mask] = result.get(mask, 0) + value
        return Exterior(result)

    __radd__ = __add__

    def __neg__(self):
        return Exterior({mask: -value for mask, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other if isinstance(other, Exterior) else -sp.sympify(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Exterior):
            other = Exterior.scalar(other)
        result = {}
        for left, a in self.terms.items():
            for right, b in other.terms.items():
                if left & right:
                    continue
                inversions = sum((right & ((1 << i)-1)).bit_count()
                                 for i in range(left.bit_length())
                                 if left & (1 << i))
                mask = left | right
                result[mask] = result.get(mask, 0) + (-1)**inversions*a*b
        return Exterior(result)

    __rmul__ = __mul__

    def dodd(self, index):
        bit = 1 << index
        return Exterior({mask ^ bit:
                         (-1)**((mask & (bit-1)).bit_count())*value
                         for mask, value in self.terms.items() if mask & bit})

    def deven(self, coordinate):
        return Exterior({mask: sp.diff(value, coordinate)
                         for mask, value in self.terms.items()})

    def coefficient(self, selected):
        """Left coefficient in initial exterior generators, remove them."""
        return Exterior({mask ^ selected: value for mask, value in self.terms.items()
                         if mask & selected == selected})

    def set_odd_zero(self, selected):
        return Exterior({mask: value for mask, value in self.terms.items()
                         if not mask & selected})

    def subs(self, replacements):
        return Exterior({mask: value.subs(replacements)
                         for mask, value in self.terms.items()})

    def is_zero(self):
        return all(sp.simplify(value) == 0 for value in self.terms.values())


def exp_nilpotent(value, maximum_degree):
    result = Exterior.scalar(1)
    power = Exterior.scalar(1)
    for degree in range(1, maximum_degree+1):
        power = power*value
        if not power.terms:
            break
        result += power*sp.Rational(1, sp.factorial(degree))
    else:
        assert not (power*value).terms, "exponential did not terminate"
    return result


def product(values):
    result = Exterior.scalar(1)
    for value in values:
        result *= value
    return result


def equal(left, right, label):
    difference = left-right
    assert difference.is_zero(), (label, difference.terms)


def levi(a, b, c):
    return int(sp.LeviCivita(a, b, c))


def su2_group_checks():
    quaternion = sp.symbols('q0:4', real=True)
    antifields = [Exterior.odd(i) for i in range(3)]

    def derivative(a, polynomial):
        result = -quaternion[a+1]*sp.diff(polynomial, quaternion[0])/2
        for b in range(3):
            tangent = (int(a == b)*quaternion[0]
                       + sum(levi(b, a, c)*quaternion[c+1] for c in range(3)))/2
            result += tangent*sp.diff(polynomial, quaternion[b+1])
        return clean(result)

    def link_derivative(a, value):
        return Exterior({mask: derivative(a, coefficient)
                         for mask, coefficient in value.terms.items()})

    def delta(value, frame_correction=True):
        result = sum((link_derivative(a, value.dodd(a)) for a in range(3)),
                     Exterior())
        if frame_correction:
            for a, b, c in itertools.product(range(3), repeat=3):
                result += sp.Rational(1, 2)*levi(a, b, c)*antifields[c]*value.dodd(b).dodd(a)
        return result

    for a, b, coordinate in itertools.product(range(3), range(3), quaternion):
        commutator = derivative(a, derivative(b, coordinate))-derivative(b, derivative(a, coordinate))
        target = -sum(levi(a, b, c)*derivative(c, coordinate) for c in range(3))
        assert clean(commutator-target) == 0
    GROUPS['actual_SU2_left_multiplication_commutator'] = 'passed'

    adjoint = sp.zeros(3)
    for a, b in itertools.product(range(3), repeat=2):
        adjoint[a, b] = ((quaternion[0]**2-sum(q*q for q in quaternion[1:]))*int(a == b)
                         +2*quaternion[a+1]*quaternion[b+1]
                         +2*quaternion[0]*sum(levi(a, c, b)*quaternion[c+1] for c in range(3)))
    for a, b, c in itertools.product(range(3), repeat=3):
        expected = sum(levi(a, d, b)*adjoint[d, c] for d in range(3))
        assert clean(derivative(a, adjoint[b, c])-expected) == 0
    for b in range(3):
        assert clean(sum(derivative(a, adjoint[a, b]) for a in range(3))) == 0
    GROUPS['full_transported_endpoint_Haar_divergence'] = 'passed'

    polynomial_basis = [sp.Integer(1), *quaternion]
    polynomial_basis += [quaternion[i]*quaternion[j]
                         for i in range(4) for j in range(i, 4)]
    for polynomial, mask in itertools.product(polynomial_basis, range(8)):
        value = Exterior({mask: polynomial})
        assert delta(delta(value)).is_zero()
    witness = Exterior({3: quaternion[0]})
    wrong = delta(delta(witness, False), False)
    equal(wrong, Exterior.scalar(-quaternion[3]/2), 'missing frame correction witness')
    assert not wrong.is_zero()
    for a, b in itertools.product(range(3), repeat=2):
        equal(delta(antifields[a]*antifields[b]),
              -sum((levi(a, b, c)*antifields[c] for c in range(3)), Exterior()),
              'quadratic antifield correction')
    GROUPS['global_frame_BV_nilpotency_and_required_correction'] = {
        'status': 'passed', 'polynomial_basis_size': len(polynomial_basis),
        'all_antifield_monomials': 8,
        'uncorrected_square_on_q0_Ustar1_Ustar2': '-q3/2'}


def source_bv_checks():
    q, mass = sp.symbols('q m', real=True)
    lamstar = sp.symbols('lambda_star0:6', real=True)
    source_j, eta = Exterior.odd(0), Exterior.odd(1)
    gluino = [Exterior.odd(i+2) for i in range(6)]
    linkstar = Exterior.odd(8)
    action_matrix = sp.zeros(6)
    for i in range(6):
        for j in range(i+1, 6):
            action_matrix[i, j] = q*(i+1)*(j+2)
            action_matrix[j, i] = -action_matrix[i, j]
    for i, value in [(0, mass), (2, sp.Integer(1)), (4, sp.Integer(2))]:
        action_matrix[i, i+1] += value
        action_matrix[i+1, i] -= value
    fermion_action = sum((sp.Rational(1, 2)*gluino[i]*action_matrix[i, j]*gluino[j]
                         for i, j in itertools.product(range(6), repeat=2)), Exterior())
    gauge_action = q*q+q
    action = gauge_action+fermion_action
    link_shift = gluino[0]+2*gluino[2]-gluino[5]
    fermion_shift = [q+1, q*q-2, 2*q+3, 1-q, q*q+1, sp.Integer(2)]

    def variation(value):
        return link_shift*value.deven(q)+sum((fermion_shift[i]*value.dodd(i+2)
                                             for i in range(6)), Exterior())

    def delta(value):
        return value.dodd(8).deven(q)-sum((value.deven(lamstar[i]).dodd(i+2)
                                          for i in range(6)), Exterior())

    hamiltonian = linkstar*link_shift-sum((lamstar[i]*fermion_shift[i]
                                         for i in range(6)), Exterior())
    assert delta(hamiltonian).is_zero()
    for value in [Exterior.scalar(q), *gluino, source_j, eta]:
        generated = delta(hamiltonian*value)-delta(hamiltonian)*value-hamiltonian*delta(value)
        equal(generated, variation(value), 'Hamiltonian odd action')
    GROUPS['canonical_antifield_signs_and_zero_full_divergence'] = 'passed'

    action_variation = variation(fermion_action)
    direct_majorana = sum((fermion_shift[i]*action_matrix[i, j]*gluino[j]
                          for i, j in itertools.product(range(6), repeat=2)), Exterior())
    cubic_in_place = -sum((sp.Rational(1, 2)*gluino[i]*link_shift
                           *sp.diff(action_matrix[i, j], q)*gluino[j]
                           for i, j in itertools.product(range(6), repeat=2)), Exterior())
    cubic_ordered = link_shift*fermion_action.deven(q)
    equal(cubic_in_place, cubic_ordered, 'ordered cubic sign')
    equal(action_variation, direct_majorana+cubic_in_place, 'complete Majorana action variation')
    assert any(mask.bit_count() == 3 and value != 0 for mask, value in cubic_ordered.terms.items())
    GROUPS['complete_action_variation_including_nonzero_cubic'] = 'passed'

    sink = (q+2)*gluino[1]+gluino[0]*gluino[2]*gluino[4]
    probe = (q*q-1)*gluino[3]+q*gluino[5]
    source_exp = exp_nilpotent(source_j*sink+eta*probe, 4)
    equal(source_exp.coefficient(3), -sink*probe, 'ordered two-source sign')
    equal(variation(eta*probe), -eta*variation(probe), 'odd probe source contact')
    equal(variation(source_j*sink), -source_j*variation(sink), 'odd sink source contact')
    GROUPS['even_source_exponent_and_both_insertion_contacts'] = 'passed'

    gaussian = sp.exp(-gauge_action)*exp_nilpotent(-fermion_action, 3)
    density = gaussian*source_exp
    bv_defect = delta(hamiltonian*density)
    direct_defect = density*(-variation(action)-source_j*variation(sink)-eta*variation(probe))
    equal(bv_defect, direct_defect, 'full first-ghost BV defect density')
    eta_defect = bv_defect.set_odd_zero(1).coefficient(2)
    equal(eta_defect, gaussian*(variation(action)*probe-variation(probe)),
          'first ghost and probe source coefficient')
    two_source_defect = bv_defect.coefficient(3)
    equal(two_source_defect,
          gaussian*(variation(action)*sink*probe-variation(sink)*probe+sink*variation(probe)),
          'both source contacts after ghost coefficient')
    assert not (gaussian*variation(action)).is_zero()
    wrong_hamiltonian = linkstar*link_shift+sum((lamstar[i]*fermion_shift[i]
                                               for i in range(6)), Exterior())
    assert not (delta(wrong_hamiltonian*density)-direct_defect).is_zero()
    GROUPS['BV_Stokes_equals_ordered_Ward_with_all_sources'] = 'passed'
    GROUPS['nonzero_unintegrated_defect_and_wrong_sign_detection'] = 'passed'

    # Independent recursive Pfaffian versus direct terminating Berezin algebra.
    def pfaffian(matrix):
        if matrix.rows == 0:
            return sp.Integer(1)
        result = 0
        for j in range(1, matrix.rows):
            complement = [i for i in range(matrix.rows) if i not in (0, j)]
            result += (-1)**(j+1)*matrix[0, j]*pfaffian(matrix.extract(complement, complement))
        return clean(result)

    fermion_gaussian = exp_nilpotent(-fermion_action, 3)
    top = sum(1 << (i+2) for i in range(6))

    def integral(value):
        # This orientation makes the complete vacuum coefficient Pf(A).
        return clean(-value.terms.get(top, 0))

    assert clean(integral(fermion_gaussian)-pfaffian(action_matrix)) == 0
    for degree in [0, 2, 4, 6]:
        for selected in itertools.combinations(range(6), degree):
            complement = [i for i in range(6) if i not in selected]
            inversions = sum(i > j for i in complement for j in selected)
            expected = (-1)**(degree//2+inversions)*pfaffian(action_matrix.extract(complement, complement))
            insertion = product(gluino[i] for i in selected)
            actual = integral(fermion_gaussian*insertion)
            assert clean(actual-expected) == 0
            derivative_inside = integral(fermion_gaussian*(insertion.deven(q)-fermion_action.deven(q)*insertion))
            assert clean(sp.diff(actual, q)-derivative_inside) == 0
    singular = {q: 0, mass: 0}
    assert pfaffian(action_matrix).subs(singular) == 0
    surviving = integral(fermion_gaussian*gluino[0]*gluino[1]).subs(singular)
    assert surviving == -2
    GROUPS['complete_Pfaffian_minors_and_derivatives_through_kernel'] = {
        'status': 'passed', 'degrees': [0, 2, 4, 6],
        'singular_matrix_rank': action_matrix.subs(singular).rank(),
        'vacuum_Pfaffian_at_kernel': '0',
        'surviving_ordered_two_field_minor': str(surviving)}


def thermal_checks():
    period = 36
    cut = period//3
    central = sp.zeros(period)
    for time in range(period):
        central[time, (time+1) % period] += sp.Rational(1, 2)*(-1 if time+1 == period else 1)
        central[time, (time-1) % period] -= sp.Rational(1, 2)*(-1 if time == 0 else 1)
    assert central.T == -central
    supported_ghost = sp.zeros(period, 1)
    supported_ghost[cut] = 1
    differentiated = central*supported_ghost
    assert differentiated[cut-1] == sp.Rational(1, 2)
    assert differentiated[cut+1] == -sp.Rational(1, 2)
    assert sum(value != 0 for value in differentiated) == 2
    GROUPS['actual_period_36_antiperiodic_summation_by_parts'] = 'passed'

    clover_endpoints = set()
    leaves_checked = 0
    for mu in range(4):
        for nu in range(mu+1, 4):
            p, q, n, r = (mu, 1), (nu, 1), (mu, -1), (nu, -1)
            for leaf in [(p, q, n, r), (q, n, r, p), (n, r, p, q), (r, p, q, n)]:
                site = [0]*4
                for axis, sign in leaf:
                    clover_endpoints.add(site[0] % period)
                    site[axis] += sign
                    clover_endpoints.add(site[0] % period)
                assert site == [0]*4
                leaves_checked += 1
    assert clover_endpoints == {period-1, 0, 1}
    assert cut not in clover_endpoints and cut != 0
    assert (period-cut-2, cut-2) == (22, 10)
    assert (period-cut-2)+(cut-2)+4 == period
    for neighboring_cut in [cut-1, cut+1]:
        assert (period-neighboring_cut-2)+(neighboring_cut-2)+4 == period
    GROUPS['all_original_clover_leaves_cut_support_and_both_arcs'] = {
        'status': 'passed', 'period': period, 'cut': cut,
        'clover_leaves': leaves_checked, 'probe_endpoint_slices': sorted(clover_endpoints),
        'unmarked_arc_lengths': [22, 10], 'marked_steps': 4}


def provenance_checks():
    provenance_path = ROOT/'source_provenance.json'
    provenance = json.loads(provenance_path.read_text())
    for entry in provenance['inputs']:
        content = (ROOT/'inputs'/entry['filename']).read_bytes()
        git_blob = hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()
        assert git_blob == entry['git_blob']
        assert hashlib.sha256(content).hexdigest() == entry['sha256']
    GROUPS['immutable_original_source_provenance'] = {
        'status': 'passed', 'inputs': len(provenance['inputs'])}


def run():
    provenance_checks()
    su2_group_checks()
    source_bv_checks()
    thermal_checks()
    result = {
        'status': 'passed',
        'groups': GROUPS,
        'exact_group_count': len(GROUPS),
        'scientific_method_groups': len(GROUPS)-1,
        'provenance_groups': 1,
        'physical_N36_gauge_integral_evaluated': False,
        'finite_QME_closure_claimed': False,
        'trajectory_mass_or_determinant_certificate': False,
        'score_increment_claimed': '0',
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    run()
