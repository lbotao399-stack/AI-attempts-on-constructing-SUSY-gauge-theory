#!/usr/bin/env python3
"""Finite rational tests for the two measured equation insertions in Issue 305."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path
import re

COUNT = Counter()
ROOTS = ("overlap_equation_scalar_dec28.md", "overlap_equation_products_dec28.md")
PINS = {
    "overlap_absolute_modulus_dec27.md": "64b90e0074fa9b9a9a95203aedb9696c237441f2",
    "overlap_absolute_ward_dec27.md": "b32307c546a36d3abd8fbba5aa6858bae6acee8d",
    "overlap_channel_rough_dec27.md": "b6916fe451b79e9b3055ce184e9b7e9196dbba6a",
    "overlap_channel_transport_dec27.md": "02fd3ce9e20f27a6548e8d090100dced22ef2bc2",
    "overlap_curvature_projection_dec27.md": "dc0b08dd826d19f136e698d31c973742f24b7e44",
    "overlap_dimension_four_batches_dec27.md": "ba74552ecbb592d43686ca57ebbec53f13af80ee",
    "overlap_dimension_four_packing_dec27.md": "b0c7ae6605ab2910323cfb94ea11509d58cb1a3a",
    "overlap_equation_application_dec27.md": "dec450381688d2fd4f7a8bd12cf6a28cea29098d",
    "overlap_equation_cells_dec27.md": "af4875a1a1c794cbd60fcc41e5de0e926ca04fb3",
    "overlap_equation_coefficients_dec27.md": "0a46259bb8712ea3a6703948eb1bdb45b4abc0fb",
    "overlap_equation_contacts_dec27.md": "6cedeb16068724934f00b64d74d5d7a1912d32c1",
    "overlap_equation_output_dec27.md": "4c774a49316f83f6f41c1f94b79fc7882073fef5",
    "overlap_equation_products_dec28.md": "c4b120b2973f67b1abafc546cf7f96de0f134bde",
    "overlap_equation_scalar_dec28.md": "79e6063d5b4a42716f1f194a244271719432d972",
    "overlap_gluino_rank_dec27.md": "76b427dfbee7982027d47cee8a6b7d04c1da9512",
    "overlap_gluino_window_dec27.md": "143292b31c0dcf22f2c15ca0c69f3e392a8d90aa",
    "overlap_joint_schedule_limits_dec26.md": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "overlap_joint_schedule_volume_dec26.md": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "overlap_marginal_current_dec27.md": "ded8854379930864d38f6ac3f2b21acf75ce1a54",
    "overlap_original_current_events_dec27.md": "066f39f36f9cdcb43d754ad9b3caa4b87225b948",
    "overlap_original_current_hybrid_dec27.md": "447ccfffabbbf4103f96167ce1f398de064e2c30",
    "overlap_original_current_matrix_dec27.md": "acf29996bf35b5d5b40bd7b2b3ae0c87598527e7",
    "overlap_original_current_prescription_dec27.md": "ead8c229f462735691838a261f357c34e3747886",
    "overlap_regulator_support_dec27.md": "23f311b25a13055655190bd1f424938a5f5b4290",
    "overlap_regulator_weights_dec27.md": "56cc8e48f68d61a2cff39613d2a56eb4ef582ecc",
    "overlap_retained_deletion_dec28.md": "7ca6b569683ff28e9a5744b371f5eec95c9c5f27",
    "overlap_schedule_null_operators_dec26.md": "bd745e458279910f444eaa5ad59139a968b680b9",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_regulator_parts_dec27.md": "c842152274a6436ce4f478aa7aa5ff5cf396eec9",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_variation_incidence_dec27.md": "02ede945f88b2757c5fedf9d1f0454448adda994",
    "overlap_variation_output_dec27.md": "797288575d8246151fb0da4e30a300594f51e840"
}


def check(label, test, *case):
    if not test:
        raise AssertionError((label, case))
    COUNT[label] += 1


def verify():
    root = Path(__file__).resolve().parent
    for path, pin in PINS.items():
        data = (root / path).read_bytes()
        check("file pins", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin, path)
        if path in ROOTS:
            refs = re.findall(r"\]\(([^:()\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", data.decode())
            check("reference count", len(refs) == data.count(b"* ["), path)
            for other, blob in refs:
                check("external inputs", PINS[other] == blob, other)


def inverse():
    for q, current, first, second, u, v in product(
            (F(-2, 5), F(1), F(3, 4)), (F(2, 3), F(7, 3)),
            *([(F(-3, 7), F(0), F(1), F(8, 5))] * 4)):
        raw = current * (q*v-u)
        beta = first + second/q
        lam = second/(current*q)
        check("projection", first*u+second*v-lam*raw == beta*u)
        if not beta:
            check("singular case", first*u+second*v == lam*raw)
            continue
        check("change of rows", beta*u+raw == q*current*v+(beta-current)*u)
        check("gauge inverse", (raw+(current/beta)*(beta*u))/q == current*v)
        check("variation inverse",
              -raw/q+(1-1/q)*(current/beta)*(beta*u) == current*(u-v))


def batch():
    # Numerators of central differences, including an arbitrary seam sign
    # and products of bumps belonging to surviving sublists.
    values = (F(0), F(1), F(3, 5))
    for left, right in product(product(values, repeat=3), repeat=2):
        for mask in range(8):
            lo = hi = F(1)
            for j in range(3):
                if mask >> j & 1:
                    lo *= left[j]
                    hi *= right[j]
            for base, lo_sign, hi_sign in product(values, (1, -1), (1, -1)):
                f, g = lo_sign * F(2, 7), hi_sign * F(-7, 9)
                difference = hi*g-lo*f-base*(g-f)
                check("profile shifts", difference == (hi-base)*g-(lo-base)*f)
                if lo == hi == base == 1:
                    check("away from contacts", difference == 0)


def completion():
    # Separate raw insertions, retained outputs, current completions,
    # the pure gluino completion, and five independent breaking parts.
    for q, ratio, trace, current, beta in product(
            (F(-5, 6), F(1), F(7, 8)), (F(3, 8), F(9, 4)),
            (F(-2, 7), F(6, 5)), (F(1), F(3, 2)), (F(-7, 5), F(1), F(2, 3))):
        e = [F(0), F(2, 9), F(-7, 2), F(3, 4), F(-13, 6)]
        e.append(q-1-sum(e))
        trace_parts = [F(1, 7), F(0), F(-5, 11), F(3, 4), F(6, 5)]
        trace_parts.append(trace-sum(trace_parts))
        sharp_parts = [F(7, 9), F(-1, 3), F(3, 4), F(0), F(1, 7)]
        sharp_parts.append(1/ratio-1-sum(sharp_parts))
        for k in range(12):
            basis = [F(i == k) for i in range(12)]
            u, v, sharp, flat, sharp_done, flat_done, gluino = basis[:7]
            actual = basis[7:]
            actual.append(u-v+ratio*sharp-sum(actual))
            raw = q*v-u
            completed = sharp_done+flat_done+raw-sharp-flat
            variation = -completed/q+(1-1/q)*current/beta*gluino
            check("same relative variation",
                  current/beta*gluino-(completed+current/beta*gluino)/q == variation)
            total = F(0)
            residual = F(0)
            for j, term in enumerate(actual):
                a = -ratio*sharp_parts[j]+e[j]/q
                b = -trace_parts[j]/trace+e[j]/q
                defect = term-e[j]*u/q-a*sharp-b*flat
                residual += defect
                row = a*sharp_done+b*flat_done+defect+e[j]*current*gluino/(q*beta)
                check("only incident corrections", row-term ==
                      a*(sharp_done-sharp)+b*(flat_done-flat)+e[j]/q*(current/beta*gluino-u))
                total += row
            check("full residual", residual == (sharp+flat-raw)/q)
            check("exact Ward sum", total-variation == ratio*sharp_done)


if __name__ == "__main__":
    for procedure in (verify, inverse, batch, completion):
        procedure()
    for label in sorted(COUNT):
        print(f"{label}: {COUNT[label]}")
    print(f"PASS {sum(COUNT.values())} exact comparisons in {len(COUNT)} groups")
    print("Analytic convergence and locality require the signed proofs.")
