#!/usr/bin/env python3
"""Exact all-coordinate controls of the physical-resolution reduction.

The matrices below are algebraic Ginsparg--Wilson controls, not asserted
gauge samples. Every fine and retained coordinate is integrated. The
analytic note supplies the physical all-field statement.
"""

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


def pf(matrix):
    """Exact skew elimination, with a nonzero pivot and its permutation sign."""
    a = sp.MutableDenseMatrix(matrix)
    result = sp.Integer(1)
    while a.rows:
        pivot = next((j for j in range(1, a.rows) if a[0, j] != 0), None)
        if pivot is None:
            return sp.Integer(0)
        if pivot != 1:
            a.row_swap(1, pivot)
            a.col_swap(1, pivot)
            result = -result
        value = a[0, 1]
        result *= value
        a = sp.MutableDenseMatrix(
            a.rows - 2, a.cols - 2,
            lambda i, j: sp.cancel(a[i + 2, j + 2]
                + (a[1, i + 2] * a[0, j + 2]
                   - a[0, i + 2] * a[1, j + 2]) / value))
    return sp.factor(result)


def zero(matrix):
    return all(sp.cancel(value) == 0 for value in matrix)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled.")

    count = 0

    def require(value):
        nonlocal count
        assert value
        count += 1

    j = sp.Matrix([[0, 1], [-1, 0]])
    chir4 = sp.diag(1, 1, -1, -1)
    spinj4 = sp.diag(j, j)
    c4 = -spinj4 * chir4
    gamma4 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    cf = sp.kronecker_product(c4, sp.eye(4))
    cc = sp.kronecker_product(c4, sp.eye(2))
    gf = sp.kronecker_product(chir4, sp.eye(4))
    gc = sp.kronecker_product(chir4, sp.eye(2))
    p = sp.kronecker_product(sp.eye(4), sp.Matrix([[1, 0, 0, 0],
                                                                [0, 1, 0, 0]]))
    scale = sp.Integer(9)
    c = (1 - 1 / scale) / 2
    precision = 1 / c
    q = precision / scale
    axial_contact = (1 + 1 / scale) / 2
    nc = cc.rows
    nf = cf.rows
    require(p * p.T == sp.eye(nc))
    require(p * cf.inv() * p.T == cc.inv())
    require(p * gf == gc * p)
    require(pf(cf) == 1 and pf(cc) == 1)

    d_nonreal = (sp.Rational(9, 25) * sp.eye(16)
        + sp.Rational(12, 25) * sp.kronecker_product(gamma4, sp.diag(j, j)))

    def diagonal_with_zeroes(indices):
        return sp.diag(*[sp.Integer(0 if i in indices else 1) for i in range(nf)])

    mixed_p = sp.kronecker_product(sp.eye(4), sp.Matrix([
        [sp.Rational(3, 5), 0, sp.Rational(4, 5), 0], [0, 1, 0, 0]]))
    require(mixed_p * mixed_p.T == sp.eye(nc))
    require(not zero(d_nonreal * mixed_p.T * mixed_p - mixed_p.T * mixed_p * d_nonreal))
    models = [
        ("nonreal_quartets", d_nonreal, p),
        ("noncommuting_actual_Schur_control", d_nonreal, mixed_p),
        ("index_four_visible_zero_and_cutoff", diagonal_with_zeroes({0, 1, 4, 5}), p),
        ("index_zero_visible_eight_zero_modes", diagonal_with_zeroes({0, 1, 4, 5, 8, 9, 12, 13}), p),
        ("index_four_invisible_zero_modes", diagonal_with_zeroes({2, 3, 6, 7}), p),
        ("all_cutoff_modes", sp.eye(nf), p),
    ]
    records = []
    coefficient_controls = 0
    for name, d, p in models:
        require(zero(gf * d + d * gf - 2 * d * gf * d))
        require(zero(d.T * cf - cf * d))
        require(zero(d.H - gf * d * gf))
        b = d + q * p.T * p
        lifted_pf = pf(cf * b)
        require(lifted_pf >= 0)
        complete = (cf * b).row_join(-precision / sp.sqrt(scale) * p.T * cc)
        complete = complete.col_join(
            (-precision / sp.sqrt(scale) * cc * p).row_join(precision * cc))
        require(zero(complete + complete.T))
        require(not any(value.has(sp.Float) for value in complete))

        invertible = b.det() != 0
        coarse = precision * (sp.eye(nc) - q * p * b.inv() * p.T) if invertible else None
        if invertible:
            require(zero(coarse.H - gc * coarse * gc))
            require(zero(coarse * gc + gc * coarse
                         - 2 * axial_contact * coarse * gc * coarse))
            require(zero(coarse.T * cc - cc * coarse))
            require(zero(coarse + coarse.H - 2 * axial_contact * coarse.H * coarse))
            # The exact Hermitian inequality is equivalent to the paired
            # singular-value bound proved in the note, checked here by LDL.
            upper = (1 / axial_contact) ** 2 * sp.eye(nc) - coarse.H * coarse
            require(upper.is_positive_semidefinite is True)
            contact_body = pf((cc * coarse).row_join(-sp.eye(nc)).col_join(
                sp.eye(nc).row_join(-axial_contact * cc.inv())))
            require(sp.cancel(contact_body - pf(cc * (sp.eye(nc) - axial_contact * coarse))) == 0)
            index = sp.trace(gf * (sp.eye(nf) - d))
            coarse_index = sp.trace(gc * (sp.eye(nc) - axial_contact * coarse))
            require(index == coarse_index)
            if index:
                require(contact_body == 0)
        else:
            index = sp.trace(gf * (sp.eye(nf) - d))
            contact_body = None
            for vector in b.nullspace():
                require(zero(d * vector) and zero(p * vector))

        norm_square = sp.Integer(0)
        for degree in range(nc + 1):
            for subset in itertools.combinations(range(nc), degree):
                if degree % 2:
                    coefficient = sp.Integer(0)
                    expected = sp.Integer(0)
                else:
                    full_subset = list(range(nf)) + [nf + i for i in subset]
                    coefficient = c ** (nc // 2) * pf(complete.extract(full_subset, full_subset))
                    expected = (c ** (nc // 2) * lifted_pf
                                * pf((cc * coarse).extract(subset, subset))) if invertible else 0
                require(sp.cancel(coefficient - expected) == 0)
                require(not coefficient.has(sp.Float))
                norm_square += coefficient * sp.conjugate(coefficient)
                coefficient_controls += 1
        upper_square = ((c ** (nc // 2) * lifted_pf) ** 2
                        * (1 + (1 / axial_contact) ** 2) ** (nc // 2))
        require(sp.cancel(upper_square - norm_square) >= 0)
        require(pf(cf * d) == (c ** (nc // 2) * lifted_pf * pf(cc * coarse) if invertible else 0))
        records.append({"model": name, "fine_dimension": nf,
                        "retained_dimension": nc, "index": str(index),
                        "lift_invertible": invertible,
                        "lifted_Pfaffian": str(lifted_pf),
                        "transformed_body": str(contact_body) if contact_body is not None else None,
                        "terminal_norm_square": str(sp.factor(norm_square))})

    # A gapped fine-lift control with a divergent retained physical source.
    # This is an algebraic obstruction to an inference, not a gauge example.
    t = sp.Symbol("t", positive=True)
    low = sp.diag(1, 1, 0, 0)
    high = sp.eye(4) - low
    d = (sp.kronecker_product(sp.eye(4), t ** 2 / (1 + t ** 2) * low + high)
         + t / (1 + t ** 2) * sp.kronecker_product(gamma4, sp.diag(j, sp.zeros(2))))
    b = d + q * p.T * p
    require(zero(gf * d + d * gf - 2 * d * gf * d))
    require(sp.trace(gf * (sp.eye(nf) - d)) == 0)
    physical_pf = pf(cf * d)
    lifted_pf = pf(cf * b)
    ratio = sp.factor(c ** (nc // 2) * lifted_pf / physical_pf)
    require(sp.limit(t ** 4 * ratio, t, 0) > 0)
    # Re B >= q: the low blocks have t^2/(1+t^2)+q and high blocks 1.
    require(0 < q <= 1)
    require(sp.simplify((t ** 2 / (1 + t ** 2) + q) - q) > 0)

    here = Path(__file__).resolve().parent
    report = {
        "status": "passed", "date": "2026-12-05", "timezone": "Asia/Shanghai",
        "author": "ChatGPT GPT-6 Astra Pro /root/axial_index", "human_operator": "Li Botao",
        "input_commit": "2a9ced296e7f9d37f23789c549d68f7b538ed243",
        "arithmetic": "Exact rational and rational-function SymPy arithmetic; floats explicitly excluded",
        "assertions": count, "full_terminal_coefficients": coefficient_controls,
        "models": records,
        "gapped_lift_divergent_source_control": {
            "physical_pfaffian": str(physical_pf), "lifted_pfaffian": str(lifted_pf),
            "retained_top_source_ratio": str(ratio),
            "positive_limit_t4_times_ratio": str(sp.limit(t ** 4 * ratio, t, 0)),
            "uniform_bound_on_inverse_of_L_times_lift": str(1 / (scale * q)),
            "scope": "Algebraic control only; it disproves inference from the displayed algebra and lift gap, not an actual gauge expectation estimate"},
        "proof_sha256": hashlib.sha256((here / "all_field_retained_density_reduction.md").read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "excluded_claims": ["Uniform actual-gauge bound on the retained top-source ratio",
                            "C14 completion", "B08 completion", "C13 local action extraction",
                            "Spatial locality or gauge-derivative bounds for the unrestricted Schur operator"],
    }
    Path(args.output).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "passed", "assertions": count,
                      "full_terminal_coefficients": coefficient_controls}))


if __name__ == "__main__":
    main()
