#!/usr/bin/env python3
"""Exact complex-row Pfaffian/source controls; no numerical continuum claims."""

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


def pfaffian(a):
    if a.rows == 0:
        return sp.Integer(1)
    total = sp.Integer(0)
    for j in range(1, a.rows):
        keep = [i for i in range(a.rows) if i not in (0, j)]
        total += (-1) ** (j + 1) * a[0, j] * pfaffian(a.extract(keep, keep))
    return sp.expand(total)


def exact_source_from_minors(a, f):
    """Full original Berezin polynomial, expanded before any inverse is used."""
    result = sp.Integer(0)
    for indices in itertools.combinations(range(a.rows), f.rows):
        complement = [i for i in range(a.rows) if i not in indices]
        sign = (-1) ** sum(i - position for position, i in enumerate(indices))
        result += sign * f.extract(range(f.rows), indices).det() * pfaffian(a.extract(complement, complement))
    return sp.simplify(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    j = sp.Matrix([[0, 1], [-1, 0]])
    s = sp.diag(j, j / 2, j / 3)
    a = -s.inv()
    checks, examples = [], []

    def check(name, condition):
        assert condition, name
        checks.append(name)

    check("contraction_skew", s.T == -s)
    check("contraction_norm_one_exact", s.H * s == sp.diag(1, 1, sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(1, 9), sp.Rational(1, 9)))
    check("action_skew", a.T == -a)
    check("original_Pfaffian_nonzero", pfaffian(a) != 0)
    for count in (2, 4, 6):
        f = sp.Matrix(count, 6, lambda r, c: ((r + 1) * (c + 3) + r * r + 2 * c) % 7 - 3 + sp.I * (((r + 2) * (c + 1) + c * c) % 5 - 2))
        check(f"{count}_rows_independent", f.rank() == count)
        covariance = (f * s * f.T).applyfunc(sp.expand)
        contraction_pf = sp.simplify(pfaffian(covariance))
        squared_pf = sp.simplify(contraction_pf * sp.conjugate(contraction_pf))
        gram_det = sp.simplify((f * f.H).det())
        row_product_squared = sp.prod(sp.simplify((f * f.H)[i, i]) for i in range(count))
        check(f"{count}_rows_bilinear_covariance_skew", covariance.T == -covariance)
        check(f"{count}_rows_Gram_bound", squared_pf <= gram_det)
        check(f"{count}_rows_Hadamard_bound", gram_det <= row_product_squared)
        check(f"{count}_rows_complete_source_identity", sp.simplify(exact_source_from_minors(a, f) / pfaffian(a) - contraction_pf) == 0)
        examples.append({"source_rows": count, "physical_coordinates": 6, "Pfaffian": str(contraction_pf), "squared_absolute_Pfaffian": str(squared_pf), "Hermitian_Gram_determinant": str(gram_det), "squared_row_norm_product": str(row_product_squared)})
    f_repeated = sp.Matrix([[1, sp.I, 0, 0, 0, 0], [1, sp.I, 0, 0, 0, 0]])
    check("repeated_source_Pfaffian_zero", pfaffian(f_repeated * s * f_repeated.T) == 0)
    check("repeated_source_Gram_zero", (f_repeated * f_repeated.H).det() == 0)
    f_complex = sp.Matrix([[1, sp.I], [0, 1]])
    check("complex_bilinear_self_product_zero", (f_complex * f_complex.T)[0, 0] == 0)
    check("complex_Hermitian_norm_nonzero", (f_complex * f_complex.H)[0, 0] == 2)
    check("complex_source_Pfaffian_nonzero", pfaffian(f_complex * j * f_complex.T) == 1)
    check("complex_Gram_sharp", (f_complex * f_complex.H).det() == 1)
    for count in (2, 4, 6):
        canonical = sp.diag(*([j] * (count // 2)))
        check(f"sharp_constant_one_{count}", pfaffian(canonical) == 1)
    result = {
        "status": "passed",
        "author": "GPT-6 Astra Pro /root/overlap_verifier",
        "human_operator": "Li Botao",
        "arithmetic": "Exact SymPy rational/complex-rational arithmetic; no floating calculation",
        "scope": "Finite controls of the stated complex-row Pfaffian inequality and original source-minor identity; no continuum or massless estimate",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "sympy_version": sp.__version__,
        "check_count": len(checks),
        "checks": checks,
        "examples": examples,
        "negative_control": "The first row (1,i) has bilinear self-product zero but squared Hermitian norm two; its two-source Pfaffian is one. The norm bound must use FF^dagger while the covariance uses FSF^T.",
    }
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text)


if __name__ == "__main__":
    main()
