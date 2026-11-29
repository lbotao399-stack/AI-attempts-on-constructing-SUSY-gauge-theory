#!/usr/bin/env python3
"""Exact tests of the stated finite BV/block theorem, not mass tuning.

The Wilson fixture is complete on 3 x 1 x 1 x 1 but has overlapping
supports and a fixed gauge background.  No original physical integral,
integrated signed center, or response determinant is certified here.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I


HERE = Path(__file__).resolve().parent
FIXTURE_PATH = HERE.parent / "comparison" / "wilson_fixture.py"
spec = importlib.util.spec_from_file_location("bv36_wilson_fixture", FIXTURE_PATH)
fixture_module = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(fixture_module)
equal = fixture_module.equal
product = fixture_module.exact_product
pfaffian = fixture_module.pfaffian


def inverse(matrix):
    return matrix.to_DM().convert_to(QQ_I).inv().to_Matrix()


def su2_cotangent():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    generator = [-sp.I * item / 2 for item in pauli]
    first = sp.Rational(3, 5) * sp.eye(2) - sp.Rational(4, 5) * sp.I * pauli[0]
    second = sp.Rational(5, 13) * sp.eye(2) - sp.Rational(12, 13) * sp.I * pauli[1]
    equal(first.H * first, sp.eye(2))
    equal(second.H * second, sp.eye(2))
    assert first * second != second * first
    original_first = generator[0] + 2 * generator[1]
    original_second = 3 * generator[1] - generator[2]
    variation = original_first * first * second + first * original_second * second
    transformed = original_first + first * original_second * first.H
    equal(variation, transformed * (first * second))
    retained_covector = 2 * generator[0] - generator[2]
    fine_covector = 5 * generator[1] + generator[2]
    old_first_covector = retained_covector
    old_second_covector = first.H * retained_covector * first + fine_covector
    pairing = lambda left, right: -2 * sp.trace(left * right)
    equal(pairing(old_first_covector, original_first)
          + pairing(old_second_covector, original_second),
          pairing(retained_covector, transformed)
          + pairing(fine_covector, original_second))
    assert pairing(first.H * retained_covector * first, original_second) != 0
    return {"noncommuting_product": True, "cotangent_pairing": True,
            "transported_second_link_term_nonzero": True}


class Exterior:
    """Finite left-ordered Grassmann algebra, exact Laurent coefficients."""
    def __init__(self, terms=None):
        self.terms = {mask: sp.expand(value) for mask, value in (terms or {}).items()
                      if sp.expand(value) != 0}

    @staticmethod
    def scalar(value):
        return Exterior({0: value})

    @staticmethod
    def variable(position):
        return Exterior({1 << position: sp.S.One})

    def __add__(self, other):
        if not isinstance(other, Exterior):
            other = Exterior.scalar(other)
        terms = dict(self.terms)
        for mask, value in other.terms.items():
            terms[mask] = terms.get(mask, 0) + value
        return Exterior(terms)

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
        terms = {}
        for first, first_value in self.terms.items():
            for second, second_value in other.terms.items():
                if first & second:
                    continue
                swaps = sum((second & ((1 << index) - 1)).bit_count()
                            for index in range(first.bit_length()) if first & (1 << index))
                mask = first | second
                terms[mask] = terms.get(mask, 0) + (-1)**swaps * first_value * second_value
        return Exterior(terms)

    __rmul__ = __mul__

    def left(self, position):
        bit = 1 << position
        return Exterior({mask ^ bit: (-1)**((mask & (bit - 1)).bit_count()) * value
                         for mask, value in self.terms.items() if mask & bit})

    def diff(self, symbol):
        return Exterior({mask: sp.diff(value, symbol) for mask, value in self.terms.items()})

    def sub(self, values):
        return Exterior({mask: value.subs(values) for mask, value in self.terms.items()})

    def remove(self, positions):
        removed = sum(1 << position for position in positions)
        return Exterior({mask: value for mask, value in self.terms.items() if not mask & removed})

    def equals(self, other):
        difference = self - other
        assert all(sp.expand(value) == 0 for value in difference.terms.values())


def bv_pushforward():
    # eta,a,b,c,d,x*,y* are all odd; a*,b*,c*,d* are even.
    eta, a, b, c, d, xstar, ystar = [Exterior.variable(index) for index in range(7)]
    x, fourier = sp.symbols("x fourier", nonzero=True)
    astar, bstar, cstar, dstar = sp.symbols("astar bstar cstar dstar")
    sine = (fourier - 1/fourier)/(2*sp.I)
    cosine = (fourier + 1/fourier)/2
    derivative_angle = lambda value: value.diff(fourier) * (sp.I * fourier)
    qx = c*cosine + a
    qy = b
    qa = Exterior.scalar(x+sine) + b*d
    qb = Exterior.scalar(cosine) + a*c
    qc = Exterior.scalar(x*sine) + a*b
    qd = Exterior.scalar(x*cosine) + b*c

    def variation(value):
        return (qx*value.diff(x) + qy*derivative_angle(value)
                + qa*value.left(1) + qb*value.left(2)
                + qc*value.left(3) + qd*value.left(4))

    def laplacian(value, fine=True):
        result = value.left(5).diff(x) - value.diff(astar).left(1) - value.diff(bstar).left(2)
        if fine:
            result += derivative_angle(value.left(6)) - value.diff(cstar).left(3) - value.diff(dstar).left(4)
        return result

    def push(value):
        # Integrate c,d with coefficient cd=1, and normalized Haar on U(1).
        integrated = {}
        for mask, coefficient in value.terms.items():
            if mask & (1 << 3) and mask & (1 << 4):
                reduced = mask ^ (1 << 3) ^ (1 << 4)
                integrated[reduced] = sp.expand(coefficient).coeff(fourier, 0)
        return Exterior(integrated)

    action = a*b + 2*c*d + (x+cosine)*a*c + sine*b*d + x*a*d
    probe = (1+cosine)*a + sine*c + x*d
    weight = 1-action + action*action*sp.Rational(1, 2)
    hamiltonian = xstar*qx + ystar*qy - astar*qa - bstar*qb - cstar*qc - dstar*qd
    # Zero divergence is checked, not assumed by the algebra test.
    laplacian(hamiltonian).equals(Exterior())
    density_at_first_ghost = weight*(1+eta*probe)*hamiltonian
    full_laplacian = laplacian(density_at_first_ghost)
    fine_zero = {cstar: 0, dstar: 0}
    coarse_zero = {astar: 0, bstar: 0}
    full_zero = {**fine_zero, **coarse_zero}
    first_then_integrate = push(full_laplacian.sub(full_zero).remove([5, 6]))
    integrate_then_first = laplacian(
        push(density_at_first_ghost.sub(fine_zero).remove([6])), fine=False
    ).sub(coarse_zero).remove([5])
    first_then_integrate.equals(integrate_then_first)
    exact_ward = push(weight*(variation(action)*probe-variation(probe)))
    first_then_integrate.left(0).equals(exact_ward)
    contact = push(weight*variation(probe))
    assert contact.terms
    without_contact = push(weight*variation(action)*probe)
    assert (without_contact-exact_ward).terms
    return {"compact_fiber": "normalized Fourier constant coefficient",
            "integrated_odd_coordinates": 2,
            "complete_source_coefficient": True,
            "pushforward_commutes_with_bv_laplacian": True,
            "nonzero_insertion_contact": {str(mask): str(value) for mask, value in sorted(contact.terms.items())}}


def wilson_schur():
    physical = fixture_module.build_fixture()
    full = physical["skew"]
    derivative = physical["full_charge"]
    retained = list(range(12)) + list(range(24, 36))
    fine = list(range(12, 24))
    rr = full.extract(retained, retained)
    rf = full.extract(retained, fine)
    fr = full.extract(fine, retained)
    ff = full.extract(fine, fine)
    inverse_fine = inverse(ff)
    schur = rr-product(rf, inverse_fine, fr)
    inverse_schur = inverse(schur)
    inverse_full = inverse(full)
    equal(schur.T, -schur)
    full_pf = pfaffian(full)
    fine_pf = pfaffian(ff)
    schur_pf = pfaffian(schur)
    equal(full_pf, fine_pf*schur_pf)
    full_charge_pf = pfaffian(physical["full_charge"])
    equal(full_charge_pf,
          pfaffian(physical["full_charge"].extract(fine, fine))
          * pfaffian(physical["full_charge"].extract(retained, retained)))
    assert full_pf != 0 and fine_pf != 0 and schur_pf != 0
    sources = sp.Matrix.vstack(physical["chi"][1], physical["chi"][0],
                               physical["current_s"][1], physical["current_t"][1])
    coarse_rows = sources[:, retained]
    fine_rows = sources[:, fine]
    retained_rows = coarse_rows-product(fine_rows, inverse_fine, fr)
    internal_pair = product(fine_rows, inverse_fine, fine_rows.T)
    full_pair = product(sources, inverse_full, sources.T)
    block_pair = internal_pair+product(retained_rows, inverse_schur, retained_rows.T)
    equal(full_pair, block_pair)
    assert internal_pair != sp.zeros(16)
    assert product(retained_rows, inverse_schur, retained_rows.T) != sp.zeros(16)
    # Every source row is explicitly bare-mass independent.
    derivative_ff = derivative.extract(fine, fine)
    derivative_rr = derivative.extract(retained, retained)
    derivative_rf = derivative.extract(retained, fine)
    derivative_fr = derivative.extract(fine, retained)
    derivative_inverse_fine = -product(inverse_fine, derivative_ff, inverse_fine)
    derivative_schur = (derivative_rr-product(derivative_rf, inverse_fine, fr)
                       - product(rf, derivative_inverse_fine, fr)
                       - product(rf, inverse_fine, derivative_fr))
    derivative_rows = -product(fine_rows, derivative_inverse_fine, fr)-product(fine_rows, inverse_fine, derivative_fr)
    derivative_internal = product(fine_rows, derivative_inverse_fine, fine_rows.T)
    derivative_block_pair = (derivative_internal
                            + product(derivative_rows, inverse_schur, retained_rows.T)
                            + product(retained_rows, inverse_schur, derivative_rows.T)
                            - product(retained_rows, inverse_schur, derivative_schur,
                                      inverse_schur, retained_rows.T))
    derivative_full_pair = -product(sources, inverse_full, derivative, inverse_full, sources.T)
    equal(derivative_block_pair, derivative_full_pair)
    full_log_derivative = sp.trace(product(inverse_full, derivative))/2
    fine_log_derivative = sp.trace(product(inverse_fine, derivative_ff))/2
    schur_log_derivative = sp.trace(product(inverse_schur, derivative_schur))/2
    equal(full_log_derivative, fine_log_derivative+schur_log_derivative)
    equal(full_pf*(derivative_full_pair+full_log_derivative*full_pair),
          fine_pf*schur_pf*(derivative_block_pair+(fine_log_derivative+schur_log_derivative)*block_pair))
    # Both complete spinor readouts for chi, S0, T0 against the same chi0.
    readouts = {}
    for label, offset in [("chi", 0), ("S0", 8), ("T0", 12)]:
        direct_matrix = full_pair[offset:offset+4, 4:8]
        block_matrix = block_pair[offset:offset+4, 4:8]
        for index, readout in enumerate([physical["charge"], physical["charge"]*physical["gamma"][0]], 1):
            equal(sp.trace(readout*direct_matrix), sp.trace(readout*block_matrix))
            readouts[f"{label}_{index}"] = str(sp.cancel(sp.trace(readout*direct_matrix)))
    return {"lattice": [3, 1, 1, 1], "temporal_condition": "antiperiodic",
            "mass": str(physical["mass"]), "full_majorana_coordinates": 36,
            "fine_majorana_coordinates": 12, "retained_majorana_coordinates": 24,
            "source_output_rows": 16, "ordered_pair_matrix_size": [16, 16],
            "pfaffian_schur_identity": True, "all_source_pairs_equal": True,
            "complete_mass_response_equal": True, "both_conditional_terms_nonzero": True,
            "full_spinor_readouts": readouts,
            "scope": "Fixed-field complete finite fixture; not original separated-cut physical integral."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="write the exact certificate")
    args = parser.parse_args()
    certificate = {"input_commit": "cf04f3e55e27f4948e592b68417876e33a29ad59",
                   "scientific_groups": 3,
                   "groups": {"su2_product_cotangent": su2_cotangent(),
                              "bv_source_pushforward": bv_pushforward(),
                              "complete_wilson_schur": wilson_schur()},
                   "new_completion_credit": "0", "reviewed_score": "1011/25"}
    path = HERE / "compatible_temporal_bv_block_certificate.json"
    if args.write:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True)+"\n")
    else:
        assert json.loads(path.read_text()) == certificate
    print(json.dumps({"scientific_groups": 3, "passed": True,
                      "physical_integral_evaluated": False, "new_completion_credit": "0"}))


if __name__ == "__main__":
    main()
