#!/usr/bin/env python3
"""Exact P04 source algebra and finite controls; not a Wilson-integral solver.

Operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro, /root.
The positive twelve-generator control is separately authored by
/root/transversality. The independent check_*.py scripts import no code
from this verifier. The analytic source theorem is in proof.md.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent


def check_original_source_algebra():
    s1, s2, t1, t2, c1, c2 = xs = sp.symbols("s1 s2 t1 t2 c1 c2")
    qs1, qs2, qt1, qt2, qc1, qc2 = qs = sp.symbols("qs1 qs2 qt1 qt2 qc1 qc2")
    p, delta = s2*t1-s1*t2, c1*t2-c2*t1
    ward = p/delta
    raw_Dp = sp.expand(sum(sp.diff(p, x)*(-q) for x, q in zip(xs, qs)))
    marked = t2*qs1-t1*qs2+s1*qt2-s2*qt1
    assert sp.expand(raw_Dp-marked) == 0

    # A full normalized derivative contains its vacuum mark. It cancels
    # from the quotient exactly, and at p=0 no c mark remains.
    hmean, A = sp.symbols("hmean A")
    dward = sum(sp.diff(ward, x)*(-q+x*hmean) for x, q in zip(xs, qs))
    root_substitution = {s1: -A*t1, s2: -A*t2}
    current_root = (t2*(qs1+A*qt1)-t1*(qs2+A*qt2))/delta
    assert sp.factor(dward.subs(root_substitution)-current_root) == 0
    for absent in (hmean, qc1, qc2):
        assert sp.diff(sp.factor(dward.subs(root_substitution)), absent) == 0

    # The coupled numerator keeps both genuine partial derivatives.
    cb, cm = sp.symbols("C_beta C_m", nonzero=True)
    bjets = sp.symbols("s1_b s2_b t1_b t2_b c1_b c2_b")
    mjets = sp.symbols("s1_m s2_m t1_m t2_m c1_m c2_m")
    pb = sum(sp.diff(p, x)*b for x, b in zip(xs, bjets))
    pm = sum(sp.diff(p, x)*m for x, m in zip(xs, mjets))
    wb = sum(sp.diff(ward, x)*b for x, b in zip(xs, bjets))
    wm = sum(sp.diff(ward, x)*m for x, m in zip(xs, mjets))
    assert sp.factor((wm-cm*wb/cb-(cb*pm-cm*pb)/(cb*delta)).subs(root_substitution)) == 0

    # Differentiate the complete Ward identity before replacing defect
    # marks. The +1 and explicit beta contact must both survive.
    rb1, rb2, bb1, bb2, r = sp.symbols("rb1 rb2 Bbeta1 Bbeta2 r")
    rs1, rs2 = c1-r*bb1-rb1, c2-r*bb2-rb2
    current = -(t1*rs2-t2*rs1)/delta
    defect = 1+(t1*(rb2+r*bb2)-t2*(rb1+r*bb1))/delta
    assert sp.factor(current-defect) == 0
    dropped_contact = 1+(t1*rb2-t2*rb1)/delta
    diff = sp.factor(current-dropped_contact)
    assert sp.factor(diff-r*(bb2*t1-bb1*t2)/delta) == 0
    assert diff.subs({r: 1, t1: 1, t2: 2, c1: 2, c2: 1, bb1: 1, bb2: 0}) == -sp.Rational(2, 3)
    return {
        "raw_numerator_current_mark_identity": "PASS",
        "root_schur_identity": "PASS",
        "root_c_marks_and_vacuum_mark_cancel": True,
        "defect_contact_reconstruction": "PASS",
        "omitted_contact_counterexample_error": "-2/3",
        "degree_scope": "2/4 in original variables; no truncation of blocked descendants",
    }


def check_matching():
    u, v, a0, M = sp.symbols("u v a0 M", real=True)
    s1, s2, c1, c2, t1, t2 = sp.symbols("s1 s2 c1 c2 t1 t2")
    basis = sp.Matrix([[c1, t1], [c2, t2]])
    sv, cv, tv = sp.Matrix([s1, s2]), basis[:, 0], basis[:, 1]
    row = basis.inv()[0, :]
    residual = sv+v*cv+a0*tv
    ward = (s2*t1-s1*t2)/(c1*t2-c2*t1)
    assert sp.factor(ward-v+(row*residual)[0]) == 0
    assert sp.factor(residual[1]*t1-residual[0]*t2
                     -(s2*t1-s1*t2-v*(c1*t2-c2*t1))) == 0

    # A moving common scalar and shear: derivatives must cancel together.
    basis = sp.Matrix([[2+u, 1-u], [u, 3+u]])
    residual = sp.Matrix([u*u+3*u, u**3-2])
    row = basis.inv()[0, :]
    error = -(row*residual)[0]
    connection = residual.diff(u)-basis.diff(u)*basis.inv()*residual
    assert sp.factor(sp.diff(error, u)+(row*connection)[0]) == 0
    transform = (u*u+1)*sp.Matrix([[1, u], [0, 1]])
    B2, e2 = transform*basis, transform*residual
    cov2 = e2.diff(u)-B2.diff(u)*B2.inv()*e2
    assert (cov2-transform*connection).applyfunc(sp.factor) == sp.zeros(2, 1)
    assert sp.factor((B2.inv()[0, :]*cov2)[0]-(row*connection)[0]) == 0

    # Exact parallel error and false moving-frame sign.
    B = sp.eye(2)
    s_ref, s_actual = sp.Matrix([-u, 0]), sp.Matrix([-u, -M*(1+u)])
    assert -(B.inv()[0, :]*s_ref)[0] == -(B.inv()[0, :]*s_actual)[0] == u
    moving_basis = sp.Matrix([[1, u], [0, 1]])
    moving_row, moving_s = moving_basis.inv()[0, :], sp.Matrix([-u, -2])
    moving_ward = -(moving_row*moving_s)[0]
    true_slope = sp.diff(moving_ward, u).subs(u, 0)
    wrong_slope = -(moving_row*moving_s.diff(u))[0].subs(u, 0)
    assert (true_slope, wrong_slope) == (-1, 1)
    return {
        "transverse_residual_identity": "PASS",
        "moving_basis_derivative": "PASS",
        "common_scalar_and_GL2_covariance": "PASS",
        "arbitrary_parallel_error_ward_difference": "0",
        "moving_frame_true_and_incomplete_slopes": ["-1", "1"],
    }


def check_product_prices():
    # Exact telescoping identities underlying the value and jet prices;
    # triangle bounds are proved in the note, not inferred from a grid.
    x, y, x0, y0, dx, dy, dx0, dy0 = sp.symbols("x y x0 y0 dx dy dx0 dy0")
    assert sp.expand(x*y-x0*y0-((x-x0)*y+x0*(y-y0))) == 0
    jet_diff = dx*y+x*dy-dx0*y0-x0*dy0
    telescoped = (dx-dx0)*y+dx0*(y-y0)+(x-x0)*dy+x0*(dy-dy0)
    assert sp.expand(jet_diff-telescoped) == 0
    return {
        "determinant_value_price": "2*(M_tau*eps_s + M_s*eps_tau)",
        "determinant_jet_price": "2*(M_tau*eps_Ds + M_Ds*eps_tau + M_Dtau*eps_s + M_s*eps_Dtau)",
        "c_channel_derivative_required": False,
    }


def check_candidate_sets():
    x = sp.symbols("x")
    q = sp.Rational
    p0, ep, d0 = x*(1-x*x), q(1, 50), q(97, 100)
    p, delta = p0-ep, 1-4*x*x
    assert q(7, 160) > ep
    assert 1-3*q(1, 10)**2 == d0
    assert 1-4*q(1, 10)**2 == q(24, 25)
    assert sp.count_roots(p, -q(3, 4), q(3, 4)) == 1
    assert p.subs(x, q(1, 50)) < 0 < p.subs(x, q(1, 49))
    assert ep/d0 == q(2, 97)
    assert sp.diff(p, x).subs(x, q(3, 4)) == -q(11, 16)
    assert sp.count_roots(delta, -q(3, 4), q(3, 4)) == 2
    assert sp.count_roots(delta, -q(1, 10), q(1, 10)) == 0
    for pole in (-q(1, 2), q(1, 2)):
        assert p.subs(x, pole) != 0

    nonstrict = x*(x*x-q(1, 4))**2
    assert sp.count_roots(nonstrict, -1, 1) == 3
    slopes = [sp.diff(nonstrict, x).subs(x, z) for z in (-q(1, 2), 0, q(1, 2))]
    assert slopes == [0, q(1, 16), 0]
    local_only = x*(1-4*x*x)**2
    assert sp.count_roots(local_only, -1, 1) == 3
    assert 8*q(1, 10)**3+16*q(1, 10)**5 < q(1, 10)
    assert 24*q(1, 10)**2+80*q(1, 10)**4 == q(31, 125) < 1
    assert local_only.subs(x, 1)-1 == 8

    t21, u20 = sp.chebyshevt(21, x), sp.chebyshevu(20, x)
    assert sp.expand(1-t21*t21-(1-x*x)*u20*u20) == 0
    many = x+t21/4
    assert sp.count_roots(many, -1, 1) == 5
    assert sp.count_roots(many, -q(1, 4), q(1, 4)) == 5
    assert sp.gcd(many, sp.diff(many, x)) == 1
    assert sp.diff(many, x).subs(x, 0) == q(25, 4)
    assert (many.subs(x, -1), many.subs(x, 1)) == (-q(5, 4), q(5, 4))
    return {
        "positive_fixture": {
            "global_numerator_error": "1/50", "reference_tube_derivative_floor": "97/100",
            "root_shift_bound": "2/97", "exact_root_bracket": ["1/50", "1/49"],
            "root_count": 1, "endpoint_derivative": "-11/16",
            "denominator_floor_on_candidate_set": "24/25", "poles_outside_candidate_set": 2,
        },
        "nonstrict_orientation_root_count": 3,
        "local_only_error_root_count": 3,
        "positive_slope_at_reference_root_control": {
            "polynomial": "x+T21(x)/4", "global_error_bound": "1/4",
            "slope_at_reference_zero": "25/4", "root_count_in_full_candidate_set": 5,
        },
    }


def check_same_regulator():
    cb, cm, ch, pb, pm, ph = sp.symbols("Cb Cm Ch pb pm ph")
    k = cb*pm-cm*pb
    mprime = -(cb*ph-ch*pb)/k
    bprime = -(cm*mprime+ch)/cb
    assert sp.factor(cb*bprime+cm*mprime+ch) == 0
    assert sp.factor(pb*bprime+pm*mprime+ph) == 0
    assert mprime.subs({ph: 0, ch: 0}) == 0
    eps = sp.Rational(1, 2592)
    actual, other = eps/4, eps/2
    assert 0 < actual < other < eps
    beta, mass, output = sp.symbols("beta mass output", real=True)
    ward = beta+mass-output-actual
    actual_graph = ward.subs(beta, output)
    other_graph = ward.subs(beta, output-mass/2)
    assert actual_graph.subs(mass, actual) == 0
    assert other_graph.subs(mass, other) == 0
    assert sp.diff(actual_graph, mass) == 1
    assert sp.diff(other_graph, mass) == sp.Rational(1, 2)
    assert sp.diff(beta, beta) == sp.diff(beta+mass/2, beta) == 1
    n = sp.symbols("N", positive=True)
    assert sp.cancel(n*(n**-5)/(n**-4)) == 1
    return {
        "coupled_root_parameter_response": "PASS",
        "exact_same_output_representation_root_drift": "0",
        "different_output_roots_with_zero_bare_source_error": [str(actual), str(other)],
        "unscaled_raw_error_counterexample_N_times_W": "1",
        "cross_cutoff_statement": "none",
    }


def positive_majorana_control():
    spec = importlib.util.spec_from_file_location("p04_positive_control", HERE/"positive_control.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.run()


def certificate():
    return {
        "schema": 1,
        "status": "PASS",
        "scope": "exact source algebra and finite logical/positive-Majorana controls; no evaluation of the full Wilson integral",
        "main_input": "e071c72aa4c73ff5faa50a160e38365ca1f70cc9",
        "proof_sha256": hashlib.sha256((HERE/"proof.md").read_bytes()).hexdigest(),
        "source_response": check_original_source_algebra(),
        "matching": check_matching(),
        "source_error_prices": check_product_prices(),
        "candidate_set_controls": check_candidate_sets(),
        "same_regulator": check_same_regulator(),
        "positive_majorana_control": positive_majorana_control(),
        "not_proved": [
            "actual interacting signed numerator endpoints",
            "actual output-coupling graph and mixed derivative bounds",
            "actual signed determinant and derivative margins on the entire candidate set",
            "common admitted all-depth or cross-cutoff family",
            "B08 completion or Lean verification",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    result = certificate()
    path = HERE/"certificate.json"
    if args.write_certificate:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    if args.check:
        assert result == json.loads(path.read_text()), "certificate differs"
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
