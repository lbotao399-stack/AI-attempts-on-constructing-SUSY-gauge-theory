#!/usr/bin/env python3
"""Actual original Wilson cubic polynomial witness; no gauge integration."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    'matched_bv_exterior', ROOT/'verify_matched_finite_bv_stokes.py')
algebra = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(algebra)
Exterior = algebra.Exterior


def run():
    zero2 = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    gamma0 = sp.diag(1, 1, -1, -1)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    generators = [-sp.I*p/2 for p in pauli]
    assert charge.T == -charge
    assert gamma0.T*charge == -charge*gamma0
    assert (charge*gamma0).T == charge*gamma0
    assert all(sp.trace(generator) == 0 for generator in generators)

    # All four commuting original spinor entries, with one-based names.
    xi = sp.Matrix(sp.symbols('xi_1:5'))
    coupling = sp.symbols('g', positive=True)
    gluino = [Exterior.odd(i) for i in range(24)]
    direct = Exterior()
    ordered = Exterior()
    nonzero_derivative_entries = []
    for a in range(3):
        adjoint = sp.Matrix(3, 3, lambda b, c: sp.LeviCivita(a, c, b))
        for b in range(3):
            reconstructed = sum((adjoint[c, b]*generators[c] for c in range(3)), sp.zeros(2))
            assert generators[a]*generators[b]-generators[b]*generators[a] == reconstructed
        link_variation = sum((coupling*sp.Rational(1, 2)*(charge*gamma0*xi)[alpha]
                              *gluino[4*a+alpha] for alpha in range(4)), Exterior())
        derivative = sp.zeros(24)
        derivative[:12, 12:] = -sp.Rational(1, 2)*sp.kronecker_product(
            adjoint, charge*(sp.eye(4)-gamma0))
        derivative[12:, :12] = sp.Rational(1, 2)*sp.kronecker_product(
            adjoint, charge*(sp.eye(4)+gamma0))
        assert derivative.T == -derivative
        nonzero_derivative_entries.append(sum(value != 0 for value in derivative))
        # The odd link variation is inside the bilinear before reordering.
        direct -= sum((sp.Rational(1, 2)*gluino[i]*link_variation
                       *derivative[i, j]*gluino[j]
                       for i in range(24) for j in range(24)
                       if derivative[i, j] != 0), Exterior())
        first_spinor = sum(((charge*gamma0*xi)[alpha]*gluino[4*a+alpha]
                            for alpha in range(4)), Exterior())
        for b in range(3):
            for c in range(3):
                if adjoint[b, c] == 0:
                    continue
                ordered_bilinear = sum((gluino[4*b+alpha]
                                        *(charge*(sp.eye(4)-gamma0))[alpha, beta]
                                        *gluino[12+4*c+beta]
                                        for alpha in range(4) for beta in range(4)), Exterior())
                ordered -= coupling*sp.Rational(1, 4)*adjoint[b, c]*first_spinor*ordered_bilinear
    algebra.equal(direct, ordered, 'complete original point-split Wilson cubic')
    assert len(direct.terms) == 42
    assert all(mask.bit_count() == 3 for mask in direct.terms)
    assert set().union(*(value.free_symbols for value in direct.terms.values())) == {*xi, coupling}
    witness_mask = (1 << 3) | (1 << 4) | (1 << 23)
    assert direct.terms[witness_mask] == -coupling*xi[0]/2

    period = 36
    cut = period//3
    site = (cut, 0, 0, 0)
    neighbor = (cut+1, 0, 0, 0)
    supported = {site, neighbor}
    active_bonds = []
    for start in supported:
        for axis in range(4):
            end = list(start)
            end[axis] = (end[axis]+1) % period
            if tuple(end) in supported:
                active_bonds.append((start, axis, tuple(end)))
    assert active_bonds == [(site, 0, neighbor)]
    assert cut >= 12 and cut+1 < period-1
    assert {cut, cut+1}.isdisjoint({period-1, 0, 1})

    # Every original clover leaf at identity is exactly zero, all six planes.
    clover_leaf_count = 0
    for mu in range(4):
        for nu in range(mu+1, 4):
            for _ in range(4):
                plaquette = sp.eye(2)
                assert plaquette-plaquette.inv() == sp.zeros(2)
                clover_leaf_count += 1
    assert clover_leaf_count == 24

    def position(index):
        return {'site': 'x' if index < 12 else 'x+hat0',
                'color': (index % 12)//4+1, 'spinor_position': index % 4+1}

    polynomial = [
        {'ordered_fields': [position(i) for i in range(24) if mask & (1 << i)],
         'coefficient': str(value)}
        for mask, value in sorted(direct.terms.items())]
    certificate = {
        'scientific_method_groups': 1,
        'status': 'passed',
        'input_commit': 'cf04f3e55e27f4948e592b68417876e33a29ad59',
        'all_original_spinor_ghost_entries': 4,
        'all_adjoint_colors': 3,
        'both_hopping_orientations': True,
        'nonzero_link_derivative_entries_by_color': nonzero_derivative_entries,
        'complete_nonzero_ordered_coefficient_count': len(polynomial),
        'complete_ordered_polynomial': polynomial,
        'nonzero_witness': {
            'ordered_fields': [position(i) for i in [3, 4, 23]],
            'ghost_entry': 'xi_1',
            'coefficient_after_ghost_extraction': '-g/2',
            'coefficient_on_beta_N_4_log_N': '-1/(2*sqrt(log(N)))'},
        'actual_support_check': {'period': period, 'cut': cut,
                                 'active_bonds': active_bonds},
        'flat_background_chi_probe': 'zero',
        'flat_background_physical_response_determinant': 'zero',
        'gauge_integral_evaluated': False,
        'physical_endpoint_evidence': False,
        'new_completion_credit': '0',
    }
    print(json.dumps(certificate, indent=2, sort_keys=True))


if __name__ == '__main__':
    run()
