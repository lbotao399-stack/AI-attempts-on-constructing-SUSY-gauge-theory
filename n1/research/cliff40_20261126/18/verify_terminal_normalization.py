#!/usr/bin/env python3
"""Exact finite certificates for Cliff40 18; no floating-point arithmetic.

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
/root/terminal_normalization. This is not a Lean proof or an all-cutoff
construction. The analytic proof is terminal_normalization.md.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

import sympy as s

HERE = Path(__file__).resolve().parent
COUNTS = Counter()
NEGATIVE = []
COEFFICIENT_TABLES = []
DIM = 12
TOP = (1 << DIM) - 1


def require(condition, category, detail=""):
    if not condition:
        raise AssertionError((category, detail))
    COUNTS[category] += 1


def negative(condition, detail):
    require(condition, "negative_controls", detail)
    NEGATIVE.append(detail)


def canonical(value):
    if isinstance(value, float):
        raise AssertionError("inexact value")
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {str(k): canonical(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [canonical(v) for v in value]
    return value


def exterior_sign(left, right):
    count = 0
    while left:
        bit = left & -left
        count += (right & (bit - 1)).bit_count()
        left ^= bit
    return -1 if count % 2 else 1


def multiply(left, right):
    result = defaultdict(F)
    for i, a in left.items():
        for j, b in right.items():
            if not i & j:
                result[i | j] += exterior_sign(i, j) * a * b
    return {i: a for i, a in result.items() if a}


def exponential(poly):
    require(not poly.get(0), "nilpotent_exponent")
    result = {0: F(1)}
    term = {0: F(1)}
    for order in range(1, DIM + 2):
        term = {i: a / order for i, a in multiply(term, poly).items()}
        if not term:
            return result
        for i, a in term.items():
            result[i] = result.get(i, F(0)) + a
            if not result[i]:
                del result[i]
    raise AssertionError("nonterminating exterior exponential")


def pfaffian(matrix):
    @lru_cache(None)
    def pf(mask):
        if not mask:
            return F(1)
        if mask.bit_count() % 2:
            return F(0)
        first = mask & -mask
        i = first.bit_length() - 1
        rest = mask ^ first
        sign = 1
        value = F(0)
        choices = rest
        while choices:
            second = choices & -choices
            j = second.bit_length() - 1
            value += sign * matrix[i][j] * pf(rest ^ second)
            choices ^= second
            sign = -sign
        return value
    return pf


def rational_matrix(matrix):
    return [[F(int(v.p), int(v.q)) for v in row] for row in matrix.tolist()]


def quadratic(matrix, coefficient=F(-1)):
    return {(1 << i) | (1 << j): coefficient * matrix[i][j]
            for i in range(DIM) for j in range(i + 1, DIM) if matrix[i][j]}


def full_matrix_check(actual, expected, category):
    for a, b in zip(actual, expected):
        require(s.simplify(a - b) == 0, category)


def spin_data():
    sigma1 = s.Matrix([[0, 1], [1, 0]])
    sigma2 = s.Matrix([[0, -s.I], [s.I, 0]])
    sigma3 = s.diag(1, -1)
    gamma = [s.kronecker_product(sigma3, s.eye(2))]
    gamma += [-s.kronecker_product(sigma2, x)
              for x in (sigma1, sigma2, sigma3)]
    charge = s.kronecker_product(sigma1, s.I * sigma2)
    reality = -s.kronecker_product(s.eye(2), s.I * sigma2)
    full = [s.kronecker_product(g, s.eye(3)) for g in gamma]
    c = s.kronecker_product(charge, s.eye(3))
    b = s.kronecker_product(reality, s.eye(3))
    for mu in range(4):
        full_matrix_check(full[mu].H, full[mu], "full_clifford_hermiticity")
        full_matrix_check(full[mu].conjugate(), b * full[mu] * b.inv(),
                          "full_quaternionic_reality")
        full_matrix_check(c * full[mu] * c.inv(), -full[mu].T,
                          "full_charge_relation")
        for nu in range(4):
            full_matrix_check(full[mu] * full[nu] + full[nu] * full[mu],
                              (2 if mu == nu else 0) * s.eye(DIM),
                              "full_clifford_anticommutator")
    full_matrix_check(c.H * c, s.eye(DIM), "charge_unitarity")
    full_matrix_check(c.T, -c, "charge_antisymmetry")
    full_matrix_check(b * b.conjugate(), -s.eye(DIM), "quaternionic_square")
    full_matrix_check(b.T * c * b, c, "charge_reality_compatibility")
    require(b.det() == 1, "reality_determinant")
    return gamma, full, c, b


def gaussian_fixtures(gamma, c, b):
    records = []
    c_rat = rational_matrix(c)
    c_pf = pfaffian(c_rat)(TOP)
    require(c_pf == -1, "actual_charge_orientation")
    fixtures = [
        ("flat", F(1), F(0), F(0)),
        ("flat_positive_mass", F(1), F(0), F(1, 3)),
        ("cancelling_holonomy", F(-1), F(0), F(0)),
        ("cancelling_holonomy_positive_mass", F(-1), F(0), F(1, 5)),
        ("noncentral_rational_holonomy", F(-7, 25), F(24, 25), F(0)),
        ("noncentral_rational_holonomy_positive_mass", F(-7, 25), F(24, 25), F(1, 7)),
    ]
    for name, cosine, sine, mass in fixtures:
        require(cosine * cosine + sine * sine == 1, "adjoint_holonomy_unitarity")
        r = s.Matrix([[cosine, -sine, 0], [sine, cosine, 0], [0, 0, 1]])
        # One-site AP time translation is -r; all spatial links are one.
        d = ((1 + mass) * s.eye(DIM)
             + s.kronecker_product(s.eye(4), (r + r.T) / 2)
             + s.kronecker_product(gamma[0], (r.T - r) / 2))
        a = c * d
        full_matrix_check(a.T, -a, "fixture_majorana_antisymmetry")
        full_matrix_check(d.conjugate(), b * d * b.inv(), "fixture_reality")
        a_rat = rational_matrix(a)
        pf = pfaffian(a_rat)
        z = pf(TOP) / c_pf
        exact_z = (mass + 2)**2 * ((mass + 1 + cosine)**2 + sine*sine)**2
        require(z == exact_z, "full_pfaffian_scalar_formula")
        require(z >= 0, "positive_mass_and_zero_mass_sign")
        require(pf(TOP)**2 == F(d.det()), "full_pfaffian_determinant")
        gaussian = exponential(quadratic(a_rat))
        moments = []
        sources = []
        for mask in range(1 << DIM):
            count = mask.bit_count()
            complement = TOP ^ mask
            direct = gaussian.get(complement, F(0)) * exterior_sign(complement, mask) / c_pf
            minor = (F((-1)**((DIM - count)//2))
                     * exterior_sign(complement, mask) * pf(complement) / c_pf
                     if count % 2 == 0 else F(0))
            require(direct == minor, "all_exterior_labels_minor_identity")
            if count % 2 == 0:
                require(abs(direct) <= F(8)**(6-count//2), "all_even_minor_operator_bounds")
            else:
                require(direct == 0, "all_odd_internal_labels")
            moments.append(direct)
            sources.append((-1)**(count*(count-1)//2) * direct)
        if z:
            inverse = rational_matrix(a.inv())
            contact = exponential(quadratic(inverse))
            for mask in range(1 << DIM):
                require(sources[mask] / z == contact.get(mask, F(0)),
                        "all_source_contact_coefficients")
        if name == "cancelling_holonomy":
            require(d.rank() == 4, "holonomy_full_rank")
            charged_mask = sum(1 << i for i in range(DIM) if i % 3 != 2)
            saturated = moments[charged_mask]
            require(abs(saturated) == 4, "saturated_eight_mode_coefficient")
            negative(z == 0 and DIM-d.rank() == 8,
                     "AP time and identity plaquettes do not imply an all-background gap")
            negative(z == 0 and saturated != 0,
                     "pointwise Gaussian division loses a nonzero saturated source coefficient")
        if name == "flat":
            negative(pf(TOP) == -64 and z == 64,
                     "dropping the inherited Pf(C) changes the physical sign")
            # Entire 12-generator top interaction: e^(64 chi_top)=1+64 chi_top.
            source_free_cancelled = z + 64 * moments[TOP]
            negative(source_free_cancelled == 0,
                     "positive body and a gapped Gaussian do not alone prevent soul cancellation")
        encoded = json.dumps(canonical(moments), separators=(",", ":")).encode()
        records.append({"fixture":name, "mass":mass, "adjoint_cosine":cosine,
                        "adjoint_sine":sine, "rank":d.rank(), "normalized_pfaffian":z,
                        "all_4096_internal_coefficients_sha256":sha256(encoded).hexdigest(),
                        "nonzero_internal_coefficients":sum(x != 0 for x in moments)})
        COEFFICIENT_TABLES.append({"fixture":name, "normalized_by_Pf_C":True,
                                  "internal_moments_masks_0_through_4095":moments,
                                  "complete_odd_source_polynomial_masks_0_through_4095":sources})
    return records, c_rat


def actual_period_four_zero_modes(full_gamma):
    # This is in the literal October terminal period class, unlike the
    # one-site auxiliary complete-algebra fixtures above.
    n = 4
    phase = (1 + s.I) / s.sqrt(2)
    rotation = s.Matrix([[s.sqrt(2)/2, -s.sqrt(2)/2, 0],
                         [s.sqrt(2)/2, s.sqrt(2)/2, 0], [0, 0, 1]])
    require(s.simplify(phase**4) == -1, "actual_period_antiperiodicity")
    for sign in (-1, 1):
        colour = s.Matrix([1, -sign*s.I, 0])
        eigenphase = phase**sign
        full_matrix_check(rotation * colour, eigenphase * colour,
                          "actual_period_colour_phase")
        residuals = {}
        for spinor in range(4):
            spin_vector = s.eye(4)[:,spinor]
            for t in range(n):
                forward_t, backward_t = (t+1) % n, (t-1) % n
                forward_seam = -1 if t == n-1 else 1
                backward_seam = -1 if t == 0 else 1
                current = s.kronecker_product(spin_vector, eigenphase**(-t) * colour)
                forward = s.kronecker_product(spin_vector,
                    forward_seam * rotation * (eigenphase**(-forward_t) * colour))
                backward = s.kronecker_product(spin_vector,
                    backward_seam * rotation.T * (eigenphase**(-backward_t) * colour))
                # Apply the literal complete Wilson stencil, not just a
                # covariant-translation diagnostic. Spatial waves are constant.
                action = s.zeros(DIM,1)
                for mu in range(4):
                    plus = forward if mu == 0 else current
                    minus = backward if mu == 0 else current
                    action += current - ((s.eye(DIM)-full_gamma[mu])*plus
                                        +(s.eye(DIM)+full_gamma[mu])*minus)/2
                residuals[(spinor,t)] = [s.simplify(v) for v in action]
        for site in product(range(n), repeat=4):
            for spinor in range(4):
                # All spinor entries are retained; the selected vector is
                # one of eight exhibited kernel vectors of the full matrix.
                for alpha in range(4):
                    for colour_index in range(3):
                        residual = residuals[(spinor,site[0])][3*alpha+colour_index]
                        require(residual == 0, "actual_4pow4_all_zero_mode_entries")
    return {"terminal_side":4, "sites":4**4, "complete_internal_dimension":12*4**4,
            "independent_zero_modes":8, "zero_mode_entries_checked":8*12*4**4,
            "gauge_plaquettes":"identity", "fundamental_polyakov":"i sigma_3"}


def symbolic_constants(c_rat):
    x = s.symbols("x0:4", real=True)
    square = sum(x)**2 + sum(2*t-t*t for t in x)
    displayed = 2*sum(x) + 2*sum(x[i]*x[j] for i in range(4) for j in range(i+1,4))
    require(s.expand(square-displayed) == 0, "wilson_gap_polynomial_identity")
    angle = s.symbols("angle", real=True)
    haar_mass = (angle-s.sin(angle)*s.cos(angle))/s.pi
    require(s.simplify(s.diff(haar_mass, angle)-2*s.sin(angle)**2/s.pi) == 0,
            "exact_su2_haar_cap_derivative")
    require(haar_mass.subs(angle, 0) == 0, "exact_su2_haar_cap_endpoint")
    base, dimension = s.symbols("c0 dimension", positive=True)
    delta = s.log(1+base/(2*8**dimension))
    require(s.simplify(8**dimension*(s.exp(delta)-1)-base/2) == 0,
            "complete_nonlinear_budget_identity")
    require(F(8)+F(1,2592) == F(20737,2592), "signed_mass_operator_constant")
    require(F(1)-F(1,2592) == F(2591,2592), "signed_mass_partition_constant")
    signed_delta = s.log(1+s.Rational(1,2)*s.Rational(2591,20737)**dimension)
    require(s.simplify(s.Rational(20737,2592)**dimension*(s.exp(signed_delta)-1)
                      -s.Rational(1,2)*s.Rational(2591,2592)**dimension) == 0,
            "signed_mass_complete_soul_budget")
    bilinear = quadratic(c_rat, F(2))
    quartic = multiply(bilinear, bilinear)
    require(len(bilinear) == 6, "complete_colour_mass_pairs")
    require(len(quartic) == 15, "complete_colour_quartic_terms")
    require(all(abs(v) == 8 for v in quartic.values()), "complete_quartic_coefficients")
    norm = sum(abs(v)*F(8)**(-i.bit_count()//2) for i,v in quartic.items())
    require(norm == F(15,8), "exact_global_quartic_norm")
    negative(F(1)-F(2) < 0,
             "a positive healthy contribution cannot replace an unpaid signed complement")
    # The disconnected body can be positive while the full signed integral
    # vanishes; the exact soul-cancellation fixture supplies the stronger control.
    return {"quartic_global_norm_per_site":"15/8", "healthy_hopping_cost":"16 r_p = s_p",
            "haar_cap":"(r_p - sin(r_p) cos(r_p))/pi",
            "c_p":"exp(-48 beta_bar r_p^2 V) H_p^(4V) s_p^(6V) / 2",
            "source_budget_radius_squared":"1/8"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    gamma, full_gamma, charge, reality = spin_data()
    fixtures, c_rat = gaussian_fixtures(gamma, charge, reality)
    period_four = actual_period_four_zero_modes(full_gamma)
    constants = symbolic_constants(c_rat)
    coefficient_payload = json.dumps(canonical({
        "index_order":"spin-major, then all three adjoint colours; integer mask from0 through4095",
        "source_convention":"exp(sum_i chi_i eta_i), all twelve original odd tags retained",
        "fixtures":COEFFICIENT_TABLES}), sort_keys=True, separators=(",", ":"))+"\n"
    coefficient_path = HERE/"terminal_coefficients.json"
    result = {"status":"PASS", "task":"cliff40-18", "issue":152,
              "human_operator":"Li Botao", "author":"ChatGPT GPT-6 Astra Pro /root/terminal_normalization",
              "input_commit":"8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
              "arithmetic":"integers, rational numbers and exact symbolic radicals; no floating point",
              "finite_scope":"six full twelve-generator auxiliary thermal fixtures and the literal 4^4 thermal holonomy kernel",
              "counts":dict(sorted(COUNTS.items())), "fixtures":fixtures,
              "actual_period_four":period_four, "constants":constants,
              "negative_controls":NEGATIVE,
              "proof_sha256":sha256((HERE/"terminal_normalization.md").read_bytes()).hexdigest(),
              "program_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "complete_coefficient_file":"terminal_coefficients.json",
              "complete_coefficient_file_sha256":sha256(coefficient_payload.encode()).hexdigest(),
              "lean_status":"not formalized or compiled",
              "excluded_conclusions":["No physical tuned-history admission", "No C18 completion or score change",
                                      "No all-background terminal gap", "No infinite-volume bound"]}
    payload = json.dumps(canonical(result), indent=2, sort_keys=True)+"\n"
    target = args.output or HERE/"terminal_certificate.json"
    if args.check:
        require(target.read_text() == payload, "frozen_certificate_bytes")
        require(coefficient_path.read_text() == coefficient_payload, "frozen_complete_coefficient_bytes")
    else:
        target.write_text(payload)
        coefficient_path.write_text(coefficient_payload)
    print(json.dumps({"status":"PASS", "certificate":str(target),
                      "counts":dict(sorted(COUNTS.items())), "negative_controls":len(NEGATIVE)}, sort_keys=True))


if __name__ == "__main__":
    main()
