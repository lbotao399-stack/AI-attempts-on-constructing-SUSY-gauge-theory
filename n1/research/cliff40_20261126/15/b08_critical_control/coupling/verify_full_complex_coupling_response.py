#!/usr/bin/env python3
"""Independent exact checks of complex source placement and mixed responses.

The auxiliary system has two gauge states and the complete four-state
Fock space of two complex modes. It is not a physical Wilson approximation.
Taylor coefficients below compute specified derivatives exactly; they are
never evaluated as approximations to a physical source or parameter law.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


HERE = Path(__file__).resolve().parent
CHECKS = []
ORDERS = [(p, q) for total in range(5) for p in range(3) for q in range(3)
          if p+q == total]
ZERO = QQ_I.zero
ONE = QQ_I.one


def check(name, value):
    if not bool(value):
        raise AssertionError(name)
    CHECKS.append(name)


def scalar(value):
    return QQ_I.convert(value)


def matrix(value):
    expanded = sp.Matrix(value).applyfunc(sp.expand)
    return DomainMatrix.from_Matrix(expanded).convert_to(QQ_I).to_dense()


def eye(n):
    return DomainMatrix.eye((n, n), QQ_I).to_dense()


def zeros(n):
    return DomainMatrix.zeros((n, n), QQ_I).to_dense()


def adjoint(value):
    rows = value.to_list()
    return DomainMatrix([[QQ_I(rows[j][i].x, -rows[j][i].y)
                          for j in range(value.shape[0])]
                         for i in range(value.shape[1])],
                        (value.shape[1], value.shape[0]), QQ_I)


def tensor(left, right):
    return matrix(sp.kronecker_product(left.to_Matrix(), right.to_Matrix()))


def trace(value):
    rows = value.to_list()
    return sum((rows[i][i] for i in range(value.shape[0])), ZERO)


def equal(left, right):
    return (left-right).is_zero_matrix


def product(*factors):
    value = eye(factors[0].shape[0])
    for factor in factors:
        value = value*factor
    return value


def power(value, order):
    return product(*([value]*order)) if order else eye(value.shape[0])


def encode(value):
    value = scalar(value)
    return {'real': str(value.x), 'imaginary': str(value.y)}


def rational(value):
    value = Fraction(value)
    return str(value.numerator)+'/'+str(value.denominator)


def conjugate(value):
    value = scalar(value)
    return QQ_I(value.x, -value.y)


def source_pins():
    registry = json.loads((HERE/'source_registry.json').read_text())
    rows = registry['sources'] + [registry['companion_dependency']]
    for row in rows:
        raw = (HERE/row['local_path']).read_bytes()
        check('exact complete source: '+row['local_path'],
              len(raw) == row['bytes']
              and hashlib.sha256(raw).hexdigest() == row['sha256']
              and hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')
                               + b'\0'+raw).hexdigest() == row['git_blob'])
    return {'repository_sources': len(registry['sources']),
            'frozen_mass_companion': 1,
            'external_analytic_references': registry['external_primary_references']}


def constants():
    q = Fraction
    partition_price = q(8, 7)*q(256, 253)*q(1024, 889)
    ratio_moment_price = q(128, 125)*q(256, 121)
    current_price = q(8, 7)*q(512, 509)*2*q(225, 163)
    check('larger-disk partition rational bound is strictly below two',
          partition_price < 2 and 1-q(135, 1024) == q(889, 1024))
    check('full ratio fourth moment rational bound is strictly below three',
          ratio_moment_price == q(32768, 15125) < 3
          and 1-q(540, 1024) == q(121, 256))
    check('spatial and kinetic exponential rational majorants',
          1/(1-q(12, 1024)) == q(256, 253)
          and 1/(1-q(24, 1024)) == q(128, 125)
          and 1/(1-q(6, 1024)) == q(512, 509))
    loss = 2*((q(16, 15))**2-1)
    check('complete two-variable nonconstant geometric sum', loss == q(62, 225))
    check('partition floor and connected logarithm constants',
          1-loss == q(163, 225) and loss/(1-loss) == q(62, 163))
    check('both complex radii shrink by exactly sixteen',
          48*16 == 768 and 1024*16 == 16384)
    check('all electric magnetic and four-spinor budget constants',
          24*2*120 == 5760 and 168*2+576*q(1, 2)*4 == 1488
          and 5760+1488 < 2**13)
    check('complete normalized current scalar price is strictly below eight',
          current_price < 8 and (2**13)**2*8 == 2**29)
    check('two independent amplitude products have the exact stated budget',
          2*(2**29)**2 == 2**59)
    check('full signed-cap mass constants',
          1-q(1, 2592) == q(2591, 2592)
          and q(768)*q(2592, 2591) == q(1990656, 2591) < 769)
    check('full signed-cap coupling and uniform-radius constants',
          q(6, 4)*q(2592, 2591) == q(3888, 2591)
          and q(12, 4*2591) == q(3, 2591)
          and q(2591+3888+3, 2591) == q(6482, 2591) < 3
          and 16384*3 == 49152)
    p, r = sp.symbols('p r', integer=True, nonnegative=True)
    check('uniform full-current powers for arbitrary derivative orders',
          sp.expand(5+6+4*p+7*r-(11+4*p+7*r)) == 0)
    z, w, rz, rw = sp.symbols('z w rz rw', nonzero=True)
    # A full finite polynomial checks both factorials and both radius
    # powers independently of the matrix coefficient recurrence below.
    cauchy_polynomial = sum((p+2*r+1)*(z/rz)**p*(w/rw)**r
                           for p in range(3) for r in range(3))
    check('all nine mixed Cauchy coefficient and factorial scalings', all(
          sp.diff(cauchy_polynomial, z, p, w, r).subs({z: 0, w: 0})
          == (p+2*r+1)*math.factorial(p)*math.factorial(r)/rz**p/rw**r
          for p, r in ORDERS))
    check('geometric bidisc calculation cannot omit the mixed monomials',
          loss-2*(2*q(1, 15)) == q(2, 225) > 0)
    return {'larger_partition_price': rational(partition_price),
            'ratio_fourth_moment_price': rational(ratio_moment_price),
            'current_scalar_price': rational(current_price),
            'partition_deviation': '62/225', 'partition_floor': '163/225',
            'connected_log_price': '62/163',
            'uniform_mass_inverse_radius_coefficient': 769,
            'uniform_coupling_inverse_radius_coefficient': 49152,
            'scope': 'Exact arithmetic and coefficient identities. Infinite Bessel, exponential-moment and Cauchy theorems remain analytic proof obligations.'}


def fermions():
    values = []
    for mode in range(2):
        raw = sp.zeros(4)
        for state in range(4):
            if state & (1 << mode):
                raw[state ^ (1 << mode), state] = (-1)**(
                    (state & ((1 << mode)-1)).bit_count())
        values.append(matrix(raw))
    check('complete two-mode four-state canonical anticommutators', all(
          equal(values[i]*values[j]+values[j]*values[i], zeros(4))
          and equal(values[i]*adjoint(values[j])+adjoint(values[j])*values[i],
                    eye(4) if i == j else zeros(4))
          for i in range(2) for j in range(2)))
    return values


def jet_constant(value):
    return {(0, 0): value}


def jet_add(*values):
    result = {}
    for value in values:
        for key, entry in value.items():
            result[key] = result[key]+entry if key in result else entry
    return {key: value for key, value in result.items() if not value.is_zero_matrix}


def jet_scale(value, coefficient):
    coefficient = scalar(coefficient)
    return {key: entry*coefficient for key, entry in value.items() if coefficient}


def jet_product(*values):
    dimension = next(iter(values[0].values())).shape[0]
    result = jet_constant(eye(dimension))
    for value in values:
        updated = {}
        for (p, q), left in result.items():
            for (r, s), right in value.items():
                if p+r <= 2 and q+s <= 2:
                    key = (p+r, q+s)
                    entry = left*right
                    updated[key] = updated[key]+entry if key in updated else entry
        result = {key: entry for key, entry in updated.items() if not entry.is_zero_matrix}
    return result


def jet_scalar_product(matrix_jet, scalar_jet):
    result = {}
    for (p, q), value in matrix_jet.items():
        for (r, s), coefficient in scalar_jet.items():
            if p+r <= 2 and q+s <= 2:
                key = p+r, q+s
                entry = value*coefficient
                result[key] = result[key]+entry if key in result else entry
    return result


def jet_adjoint(value):
    """Adjoint the constant matrices while keeping both parameters holomorphic."""
    return {key: adjoint(entry) for key, entry in value.items()}


def scalar_trace_jet(value):
    return {key: trace(entry) for key, entry in value.items()}


def scalar_product(left, right):
    result = {}
    for (p, q), a in left.items():
        for (r, s), b in right.items():
            if p+r <= 2 and q+s <= 2:
                key = p+r, q+s
                result[key] = result.get(key, ZERO)+a*b
    return result


def quotient(numerator, denominator):
    result = {}
    for p, q in ORDERS:
        remainder = numerator.get((p, q), ZERO)
        for (r, s), value in denominator.items():
            if (r or s) and r <= p and s <= q:
                remainder -= value*result.get((p-r, q-s), ZERO)
        result[p, q] = remainder/denominator[0, 0]
    return result


def logarithm(denominator):
    base = denominator[0, 0]
    nonconstant = {key: value/base for key, value in denominator.items() if key != (0, 0)}
    result = {key: ZERO for key in ORDERS}
    term = {(0, 0): ONE}
    for order in range(1, 5):
        term = scalar_product(term, nonconstant)
        for key, value in term.items():
            result[key] += value*scalar(sp.Rational((-1)**(order+1), order))
    return result


def derivative(value, p, q):
    return value.get((p, q), ZERO)*scalar(math.factorial(p)*math.factorial(q))


def duhamel(word, p, q):
    """Independent labeled-mark sum, retaining the order of every factor."""
    dimension = word[0][0, 0].shape[0]
    total = ZERO
    for placements in itertools.product(range(len(word)), repeat=p+q):
        mass_counts = [placements[:p].count(i) for i in range(len(word))]
        beta_counts = [placements[p:].count(i) for i in range(len(word))]
        factors = []
        for i, factor in enumerate(word):
            counts = mass_counts[i], beta_counts[i]
            entry = factor.get(counts)
            if entry is None or entry.is_zero_matrix:
                break
            factors.append(entry*scalar(math.factorial(counts[0])*math.factorial(counts[1])))
        else:
            total += trace(product(*factors))
    return total


def setup():
    i2, i4, i8 = eye(2), eye(4), eye(8)
    sx = matrix([[0, 1], [1, 0]])
    sy = matrix([[0, -sp.I], [sp.I, 0]])
    sz = matrix([[1, 0], [0, -1]])
    c0, c1 = fermions()
    pair = c0*c1
    mixing = adjoint(c0)*c1
    e = i4 + pair*scalar((1+sp.I)/3) + mixing*scalar(2*sp.I/5)
    fhalf = adjoint(e)*e
    check('complete complex pairing density is positive by an invertible Gram factor',
          e.to_Matrix().det() != 0 and equal(fhalf, adjoint(fhalf)))
    gauge_half = matrix([[1, 20*sp.I/33], [-20*sp.I/33, 1]])
    kinetic_half = matrix([[1, 0], [0, 2]])
    gauge_a = kinetic_half*gauge_half
    gauge_u = matrix([[sp.Rational(99, 101), -20*sp.I/101],
                      [-20*sp.I/101, sp.Rational(99, 101)]])
    gauge_s = adjoint(gauge_u)*gauge_a
    check('exact rational nontrivial polar unitary on gauge factors',
          equal(adjoint(gauge_u)*gauge_u, i2)
          and equal(gauge_s, adjoint(gauge_s))
          and trace(gauge_s).y == 0 and trace(gauge_s).x > 0
          and gauge_s.to_Matrix().det() > 0)
    kh = tensor(kinetic_half, i4)
    mh = tensor(gauge_half, fhalf)
    a = kh*mh
    u = tensor(gauge_u, i4)
    s = adjoint(u)*a
    troot = a*adjoint(u)
    t = a*adjoint(a)
    ts = adjoint(a)*a
    density = mh*mh
    check('all real-base polar identities on the complete eight-state space',
          equal(a, u*s) and equal(a, troot*u)
          and equal(s*s, ts) and equal(troot*troot, t)
          and equal(u*ts*adjoint(u), t)
          and equal(troot, adjoint(troot)) and equal(s, adjoint(s)))
    check('real density and kinetic factor genuinely do not commute',
          not equal(kh*density, density*kh))
    n0, n1 = adjoint(c0)*c0, adjoint(c1)*c1
    pair_real, pair_imag = pair+adjoint(pair), (pair-adjoint(pair))*scalar(sp.I)
    number_mix = (mixing-adjoint(mixing))*scalar(sp.I)
    qjet = {
        (0, 0): i8,
        (1, 0): (tensor(i2, i4+n0+n1*scalar(2))+tensor(sx, pair_real))*scalar(sp.Rational(1, 12)),
        (0, 1): (tensor(sy, i4+number_mix)+i8)*scalar(sp.Rational(1, 10)),
        (1, 1): (tensor(sz, pair_imag)+tensor(sx, n0-n1))*scalar(sp.Rational(1, 15)),
        (2, 0): (i8+tensor(sy, n0+n1))*scalar(sp.Rational(1, 18)),
        (0, 2): (tensor(sx, i4)+tensor(i2, pair_real))*scalar(sp.Rational(1, 20)),
    }
    check('complete joint-density coefficients are Hermitian and noncommuting',
          all(equal(value, adjoint(value)) for value in qjet.values())
          and not equal(qjet[1, 0]*qjet[0, 1], qjet[0, 1]*qjet[1, 0]))
    rjet = {(0, 0): i8,
            (0, 1): tensor(matrix([[sp.Rational(3, 4), 0], [0, sp.Rational(5, 12)]]), i4)}
    d = tensor(matrix([[sp.I, 0], [0, 2*sp.I]]), i4)
    annih = [tensor(i2, c0), tensor(i2, c1)]
    check('skew generator and all canonical rows have required kinetic commutations',
          equal(adjoint(d), d*scalar(-1))
          and all(equal(d*c, c*d) and equal(kh*c, c*kh) for c in annih))
    gamma = [sp.diag(1, 1, -1, -1)]
    for pauli in (sx, sy, sz):
        raw = sp.zeros(4)
        raw[:2, 2:] = sp.I*pauli.to_Matrix()
        raw[2:, :2] = -sp.I*pauli.to_Matrix()
        gamma.append(raw)
    reflection = sp.Matrix([[0, 0, 0, 1], [0, 0, -1, 0],
                            [0, -1, 0, 0], [1, 0, 0, 0]])
    electric_gamma = gamma[0]*gamma[1]
    magnetic_gamma = gamma[1]*gamma[2]
    check('full four-spinor electric magnetic and reflection identities',
          -electric_gamma.conjugate()*reflection == reflection*electric_gamma
          and magnetic_gamma.conjugate()*reflection == reflection*magnetic_gamma
          and all(gamma[i]*gamma[j]+gamma[j]*gamma[i]
                  == (2*sp.eye(4) if i == j else sp.zeros(4))
                  for i in range(4) for j in range(4)))
    h = sx+sy*scalar(2)
    mag_rows = [tensor(h, c0), tensor(h, c1),
                tensor(h, adjoint(c1))*scalar(-1), tensor(h, adjoint(c0))]
    return {'kh': kh, 'mh': mh, 'a': a, 'u': u, 's': s, 'troot': troot,
            't': t, 'ts': ts, 'density': density, 'qjet': qjet, 'rjet': rjet,
            'd': d, 'annih': annih, 'electric_gamma': electric_gamma,
            'magnetic_gamma': magnetic_gamma, 'reflection': reflection,
            'mag_rows': mag_rows, 'beta': 5}


def polynomial_value(value, z, w):
    return sum((entry*(z**p*w**q) for (p, q), entry in value.items()), zeros(8))


def primitive_jets(data, explicit_beta_response=True):
    constant = jet_constant
    mh, kh, d = data['mh'], data['kh'], data['d']
    density = jet_product(constant(mh), data['qjet'], constant(mh))
    c0, c1 = data['annih']
    coherent = [jet_product(constant(c0), density),
                jet_product(constant(c1), density),
                jet_scale(jet_product(density, constant(adjoint(c1))), -1),
                jet_product(density, constant(adjoint(c0)))]
    electric = [jet_add(jet_product(constant(d), value),
                        jet_product(value, constant(d))) for value in coherent]
    inverse_beta = {(0, order): scalar(sp.Rational((-1)**order, data['beta']**(order+1)))
                    for order in range(3 if explicit_beta_response else 1)}
    magnetic = [jet_scale(jet_product(constant(mh),
                  jet_add(jet_product(constant(row), data['qjet']),
                          jet_product(data['qjet'], constant(row))), constant(mh)),
                  sp.Rational(1, 2)) for row in data['mag_rows']]
    raw = []
    for a in range(4):
        terms = [jet_scale(jet_scalar_product(electric[b], inverse_beta),
                           data['electric_gamma'][a, b]) for b in range(4)]
        terms += [jet_scale(magnetic[b], data['magnetic_gamma'][a, b]) for b in range(4)]
        raw.append(jet_add(*terms))
    full = [jet_product(constant(kh), value, constant(kh)) for value in raw]
    return density, coherent, electric, raw, full


def primitive_values(data, z, w):
    mh, kh, d = data['mh'], data['kh'], data['d']
    q = polynomial_value(data['qjet'], z, w)
    density = mh*q*mh
    c0, c1 = data['annih']
    coherent = [c0*density, c1*density, density*adjoint(c1)*scalar(-1), density*adjoint(c0)]
    electric = [d*value+value*d for value in coherent]
    magnetic = [mh*(row*q+q*row)*mh*scalar(sp.Rational(1, 2)) for row in data['mag_rows']]
    raw = [sum((electric[b]*(scalar(data['electric_gamma'][a, b])/(scalar(data['beta'])+w))
                + magnetic[b]*scalar(data['magnetic_gamma'][a, b])
                for b in range(4)), zeros(8)) for a in range(4)]
    return density, raw, [kh*value*kh for value in raw]


def ordered_trace(vacuum, probe, sink, N=5, separation=2):
    return trace(product(power(vacuum, N-separation-1), probe,
                         power(vacuum, separation-1), sink))


def exact_placement(data):
    z, w = scalar((1+2*sp.I)/10), scalar(sp.I)
    q = polynomial_value(data['qjet'], z, w)
    r = polynomial_value(data['rjet'], z, w)
    density, raw, full = primitive_values(data, z, w)
    _, raw_conjugate, full_conjugate = primitive_values(data, conjugate(z), conjugate(w))
    sharp_raw = [adjoint(value) for value in raw_conjugate]
    sharp_full = [adjoint(value) for value in full_conjugate]
    kh, a, u, s, th = (data[key] for key in ('kh', 'a', 'u', 's', 'troot'))
    kinetic = kh*r*kh
    centered = kh*density*kh
    N, separation = 5, 2
    original_partition = trace(power(kinetic*density, N))
    middle_partition = trace(power(adjoint(a)*r*a*q, N))
    density_centered = trace(power(s*adjoint(u)*r*u*s*q, N))
    kinetic_centered = trace(power(th*r*th*u*q*adjoint(u), N))
    check('all exact noncommuting original partition representations',
          original_partition == middle_partition == density_centered == kinetic_centered)
    check('the fixed-real unitary cannot be dropped from the middle density',
          trace(power(th*r*th*q, N)) != original_partition)
    check('full normal kinetic ratio cannot be moved through the real density',
          trace(power(data['ts']*r*q, N)) != original_partition
          and not equal(r*data['density'], data['density']*r))
    check('normal ratio commutes K and each J in both adjoint orders',
          equal(r*adjoint(r), adjoint(r)*r) and equal(r*kh, kh*r)
          and all(equal(r*data['d']*c, data['d']*c*r)
                  and equal(r*adjoint(data['d']*c), adjoint(data['d']*c)*r)
                  for c in data['annih']))
    check('complex density transfer has exact fixed-real factorization',
          equal(centered, th*u*q*adjoint(u)*th))
    check('all four backward sources are holomorphic conjugate-parameter adjoints',
          all(equal(sharp_full[a], sum((full[b]*scalar(data['reflection'][a, b])
                                       for b in range(4)), zeros(8))) for a in range(4))
          and all(not equal(sharp_full[a], adjoint(full[a])) for a in range(4)))
    d = data['d']
    commutator = d*centered-centered*d
    check('both exact electric density orderings with nonzero coefficient derivatives',
          not commutator.is_zero_matrix and all(
              equal(d*c*centered+c*centered*d,
                    (d*c*centered)*scalar(2)-c*commutator)
              and equal(d*centered*adjoint(c)+centered*adjoint(c)*d,
                        centered*adjoint(d*c)*scalar(-2)+commutator*adjoint(c))
              for c in data['annih']))
    check('omitting the electric density commutator changes the complete primitive',
          all(not (c*commutator).is_zero_matrix for c in data['annih']))

    complete = []
    omitted_ratio = []
    wrong_backward = []
    for arow in range(4):
        row = []
        for brow in range(4):
            original = ordered_trace(density*kinetic, sharp_raw[brow]*kinetic,
                                     raw[arow]*kinetic, N, separation)
            represented = ordered_trace(centered*r, sharp_full[brow]*r,
                                        full[arow]*r, N, separation)
            check('complete two-source kinetic placement spinor '+str((arow, brow)),
                  original == represented)
            row.append(encode(represented/original_partition))
            omitted_ratio.append(ordered_trace(centered*r, sharp_full[brow],
                                                full[arow]*r, N, separation))
            wrong_backward.append(ordered_trace(centered*r, adjoint(full[brow])*r,
                                                 full[arow]*r, N, separation))
        complete.append(row)
    check('omitting a source-boundary kinetic ratio is detected by full readouts',
          any(omitted_ratio[4*a+a] != ordered_trace(centered*r, sharp_full[a]*r,
                                                   full[a]*r, N, separation)
              for a in range(4)))
    check('same-complex-parameter adjoint corrupts the complete holomorphic readouts',
          any(wrong_backward[4*a+a] != ordered_trace(centered*r, sharp_full[a]*r,
                                                    full[a]*r, N, separation)
              for a in range(4)))
    abs_ratio = tensor(matrix([[sp.Rational(5, 4), 0], [0, sp.Rational(13, 12)]]), eye(4))
    phase = r*abs_ratio.inv()
    check('normal ratio phase is unitary but does not commute with the transfer',
          equal(adjoint(phase)*phase, eye(8))
          and not equal(phase*data['t'], data['t']*phase))
    sandwiched = th*r*th
    first = trace(power(adjoint(sandwiched)*sandwiched, 2))
    middle = trace(power(th*abs_ratio*th, 4))
    last = trace(power(data['t'], 4)*power(abs_ratio, 4))
    check('full noncommuting normal-ratio Holder and trace inequalities at exponent four',
          first.y == middle.y == last.y == 0 and 0 < first.x <= middle.x <= last.x)
    return {'states': 8, 'gauge_states': 2, 'fermion_states': 4,
            'spinor_outputs': 4, 'complete_spinor_pairs': 16,
            'auxiliary_period': N, 'auxiliary_separation': separation,
            'complex_mass_increment': encode(z), 'complex_coupling_increment': encode(w),
            'exact_partition': encode(original_partition),
            'complete_normalized_source_matrix': complete,
            'normal_ratio_trace_inequality': {'first': encode(first), 'middle': encode(middle),
                                            'last': encode(last)},
            'scope': 'Complete finite auxiliary identity checks at a complex point, not an evaluation inside a physical Wilson parameter disk.'}


def mixed_responses(data):
    constant = jet_constant
    density, coherent, electric, raw, full = primitive_jets(data)
    kh, d = data['kh'], data['d']
    r = data['rjet']
    centered = jet_product(constant(kh), density, constant(kh))
    vacuum = jet_product(centered, r)
    N, separation = 5, 2
    vacuum_word = [vacuum]*N
    partition = scalar_trace_jet(jet_product(*vacuum_word))
    check('real base partition and complete mixed density marks are nonzero',
          partition[0, 0].y == 0 and partition[0, 0].x > 0
          and partition[1, 0] != ZERO and partition[0, 1] != ZERO
          and partition[1, 1] != ZERO)
    for p, q in [(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)]:
        check('independent ordered vacuum Duhamel marks '+str((p, q)),
              derivative(partition, p, q) == duhamel(vacuum_word, p, q))
    log_partition = logarithm(partition)
    z0, zm, zb, zmb = (derivative(partition, p, q)
                       for p, q in [(0, 0), (1, 0), (0, 1), (1, 1)])
    zmm, zmmb = derivative(partition, 2, 0), derivative(partition, 2, 1)
    check('complete mixed connected vacuum subtraction',
          derivative(log_partition, 1, 1) == zmb/z0-zm*zb/z0**2)
    check('third mixed connected vacuum response has both repeated-mark subtractions',
          derivative(log_partition, 2, 1)
          == zmmb/z0-zmm*zb/z0**2-scalar(2)*zm*zmb/z0**2+scalar(2)*zm**2*zb/z0**3)
    check('missing vacuum connected subtraction is detected',
          derivative(log_partition, 1, 1) != zmb/z0)
    no_kinetic_mark = scalar_trace_jet(jet_product(*([centered]*N)))
    check('coupling derivative of the full kinetic ratio cannot be omitted',
          derivative(partition, 0, 1) != derivative(no_kinetic_mark, 0, 1))
    probe = [jet_product(jet_adjoint(value), r) for value in full]
    sink = [jet_product(value, r) for value in full]
    diagonal_numerators = []
    all_coefficients = []
    for a in range(4):
        row = []
        for b in range(4):
            word = [vacuum]*(N-separation-1)+[probe[b]]+[vacuum]*(separation-1)+[sink[a]]
            numerator = scalar_trace_jet(jet_product(*word))
            normalized = quotient(numerator, partition)
            check('independent complete source mixed Duhamel marks '+str((a, b)),
                  derivative(numerator, 1, 1) == duhamel(word, 1, 1))
            n0, nm, nb, nmb = (derivative(numerator, p, q)
                               for p, q in [(0, 0), (1, 0), (0, 1), (1, 1)])
            explicit = (nmb/z0-nm*zb/z0**2-nb*zm/z0**2
                        -n0*zmb/z0**2+scalar(2)*n0*zm*zb/z0**3)
            check('complete normalized mixed response including cross subtraction '+str((a, b)),
                  derivative(normalized, 1, 1) == explicit
                  and all(scalar_product(normalized, partition).get(key, ZERO)
                          == numerator.get(key, ZERO) for key in ORDERS))
            if a == b:
                diagonal_numerators.append(numerator)
                check('all four source outputs detect lost cross normalization '+str(a),
                      n0*zm*zb != ZERO
                      and derivative(normalized, 1, 1)
                      != explicit-scalar(2)*n0*zm*zb/z0**3)
                check('independent third-order source marks '+str(a),
                      derivative(numerator, 2, 1) == duhamel(word, 2, 1))
            row.append({str(key): encode(derivative(normalized, *key)) for key in ORDERS})
        all_coefficients.append(row)

    # Both full spinor readouts use every original output with its specified
    # coefficient. Their original source identities are tested coefficientwise.
    numerator_readouts = []
    normalized_readouts = []
    for weights in ([1, 1, 1, 1], [1, 1, -1, -1]):
        value = {key: sum((diagonal_numerators[a].get(key, ZERO)*scalar(weights[a])
                          for a in range(4)), ZERO) for key in ORDERS}
        numerator_readouts.append(value)
        normalized_readouts.append(quotient(value, partition))
    m = scalar(sp.Rational(-1, 2592))
    current = normalized_readouts[0]
    supercurrent = normalized_readouts[1]
    defect = {key: -supercurrent[key]-m*current[key]
              -current.get((key[0]-1, key[1]), ZERO) for key in ORDERS}
    check('holomorphic Ward defect uses m+z and every explicit repeated mass mark', all(
          derivative(defect, p, q)
          == -derivative(supercurrent, p, q)-m*derivative(current, p, q)
             -(scalar(p)*derivative(current, p-1, q) if p else ZERO)
          for p, q in ORDERS))
    check('using m in place of m+z loses the original explicit mass term',
          derivative(defect, 1, 1)
          != -derivative(supercurrent, 1, 1)-m*derivative(current, 1, 1))
    _, _, _, _, wrong_full = primitive_jets(data, explicit_beta_response=False)
    wrong_probe = jet_product(jet_adjoint(wrong_full[0]), r)
    wrong_sink = jet_product(wrong_full[0], r)
    wrong_numerator = scalar_trace_jet(jet_product(
        *([vacuum]*(N-separation-1)+[wrong_probe]+[vacuum]*(separation-1)+[wrong_sink])))
    check('explicit complex electric denominator contributes to the mixed response',
          derivative(quotient(wrong_numerator, partition), 1, 1)
          != derivative(quotient(diagonal_numerators[0], partition), 1, 1))

    # Product of two complete scalar expectations: the ordinary two-history
    # Leibniz identity, checked independently from quotient convolution.
    independent = scalar_product(normalized_readouts[0], normalized_readouts[1])
    first, second = normalized_readouts
    check('independent integrated histories keep all four mixed product terms',
          derivative(independent, 1, 1)
          == derivative(first, 1, 1)*second[0, 0]
             +derivative(first, 1, 0)*derivative(second, 0, 1)
             +derivative(first, 0, 1)*derivative(second, 1, 0)
             +first[0, 0]*derivative(second, 1, 1))
    return {'auxiliary_period': N, 'auxiliary_separation': separation,
            'coefficient_orders': [list(key) for key in ORDERS],
            'independent_vacuum_mark_orders': [[1, 0], [0, 1], [1, 1], [2, 1], [1, 2]],
            'independent_source_mark_orders': {'all16_spinor_pairs': [1, 1],
                                               'all4_diagonal_outputs': [2, 1]},
            'vacuum_derivatives': {str(key): encode(derivative(partition, *key)) for key in ORDERS},
            'connected_vacuum_derivatives': {str(key): encode(derivative(log_partition, *key))
                                            for key in ORDERS if key != (0, 0)},
            'complete_normalized_source_derivatives': all_coefficients,
            'scope': 'These exact finite derivative coefficients include all required noncommuting mark placements. They are not parameter approximations or a physical source-degree restriction.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument('--write', action='store_true')
    actions.add_argument('--check', action='store_true')
    args = parser.parse_args()
    sources = source_pins()
    constant_receipt = constants()
    data = setup()
    placement = exact_placement(data)
    print('Complete eight-state complex placement and all four sources checked.', flush=True)
    responses = mixed_responses(data)
    certificate = {
        'verifier_author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_force_signal',
        'theorem_author': 'ChatGPT, GPT-6 Astra Pro, /root',
        'human_operator': 'Li Botao', 'date': '2026-11-27',
        'timezone': 'America/Los_Angeles',
        'scientific_parent': '1dec137e4844d857daa04947614ccaa66dc733da',
        'source_checks': sources, 'rational_constants': constant_receipt,
        'complete_complex_placement': placement, 'complete_mixed_responses': responses,
        'named_assertions': len(CHECKS), 'assertions': CHECKS,
        'scope': 'Independent exact auxiliary verifier. The infinite physical Bessel series, all-volume moment control, analytic trace domains and Cauchy assertions remain in the separately reviewed proof. No physical determinant lower anchor or new milestone credit is certified.'}
    destination = HERE/'full_complex_coupling_response_certificate.json'
    if args.write:
        destination.write_text(json.dumps(certificate, indent=2)+'\n')
        print('WROTE: '+str(len(CHECKS))+' named exact checks.')
    else:
        if certificate != json.loads(destination.read_text()):
            raise AssertionError('Frozen certificate mismatch')
        print('PASS: '+str(len(CHECKS))+' named exact checks; certificate unchanged.')


if __name__ == '__main__':
    main()
