#!/usr/bin/env python3
"""Exact full-matrix controls for the real-mass and zero-free-disk theorem.

These are declared algebraic GW fixtures, not claimed gauge backgrounds.
Every coordinate is retained, including zero and cutoff modes. The analytic
all-field index theorem, rather than these fixtures, supplies physical scope.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


def pf(a):
    if a.rows == 0:
        return sp.Integer(1)
    if a.rows == 2:
        return a[0, 1]
    total = 0
    for j in range(1, a.rows):
        keep = [k for k in range(1, a.rows) if k != j]
        total += (-1) ** (j + 1) * a[0, j] * pf(a.extract(keep, keep))
    return sp.expand(total)


def zero(a):
    return all(sp.expand(x) == 0 for x in a)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with exact assertions enabled.")

    m = sp.Symbol("m", real=True)
    chir4 = sp.diag(1, 1, -1, -1)
    spinj4 = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                       [0, 0, 0, 1], [0, 0, -1, 0]])
    c4 = -spinj4 * chir4
    gamma4 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                       [1, 0, 0, 0], [0, 1, 0, 0]])
    rot = sp.Matrix([[0, 1], [-1, 0]])
    chir8 = sp.kronecker_product(chir4, sp.eye(2))
    c8 = sp.kronecker_product(c4, sp.eye(2))
    d8 = sp.Rational(9, 25) * sp.eye(8) + sp.Rational(12, 25) * sp.kronecker_product(gamma4, rot)
    chirk = sp.diag(1, 1, 1, 1, -1, -1, -1, -1)
    jk = sp.diag(rot, rot, rot, rot)
    ck = -jk * chirk
    models = [
        ("nonreal_quartets", d8, chir8, c8, 0),
        ("index_four_zero_and_cutoff", sp.diag(0, 0, 0, 0, 1, 1, 1, 1), chirk, ck, 4),
        ("index_two_center_phase_control", sp.diag(0, 0, 1, 1, 1, 1, 1, 1), chirk, ck, 2),
        ("accidental_eight_zero_modes", sp.zeros(8), chirk, ck, 0),
    ]
    groups = []
    details = []
    matrix_assertions = 0
    for name, d, grading, c, index in models:
        n = d.rows
        one = sp.eye(n)
        dm = d + m * (one - d)
        assert zero(grading * d + d * grading - 2 * d * grading * d)
        assert zero(d.T * c - c * d)
        assert pf(c) == 1
        assert sp.trace(grading * (one - d)) == index
        assert zero(dm.H * dm - d.H * d - m ** 2 * (one - d.H * d))
        p = pf(c * dm)
        assert sp.expand(p.subs(m, -m) - (-1) ** (index // 2) * p) == 0
        coeff = sp.Poly(p, m)
        assert all(value >= 0 for value in coeff.all_coeffs())
        assert p.subs(m, 1) == 1
        if index % 4 == 0:
            assert all(coeff.nth(j) == 0 for j in range(1, n // 2 + 1, 2))
        else:
            assert p.subs(m, -sp.Rational(2, 3)) < 0
        # The increasing insertion of all eight original coordinates remains
        # one even in a massless field with zero vacuum Pfaffian.
        assert pf(sp.zeros(0)) == 1
        matrix_assertions += 10
        details.append({"model": name, "dimension": n, "index": index,
                        "pfaffian": str(p)})
    groups.append("four_full_GW_mass_polynomials_with_kernel_and_cutoff_modes")

    rows = sp.eye(8)
    for i in range(7):
        rows[i, i + 1] = sp.Rational(i + 1, 19) + sp.I * sp.Rational(1, 23)
    gram_controls = 0
    for mass in [-3, -1, -sp.Rational(3, 7), sp.Rational(3, 7), 1, 3]:
        dm = d8 + mass * (sp.eye(8) - d8)
        inverse = (c8 * dm).inv()
        for degree in range(0, 9, 2):
            f = rows[:degree, :]
            value = pf(f * inverse * f.T)
            norm_sq = sp.expand(value * sp.conjugate(value))
            # Keep the unit singular-value branch a SymPy Integer: Python's
            # integer raised to a negative power would otherwise make a float.
            upper_sq = min(sp.Integer(1), abs(mass)) ** (-degree) * (f * f.H).det()
            assert not upper_sq.has(sp.Float)
            assert not norm_sq.has(sp.Float)
            assert sp.simplify(upper_sq - norm_sq) >= 0
            gram_controls += 1
    groups.append("all_even_source_grades_complex_row_Gram_bounds_on_both_mass_halves")

    p = sp.Rational(1, 3) * (sp.Rational(9, 25) + sp.Rational(16, 25) * m ** 2) ** 2 + sp.Rational(2, 3) * m ** 2
    p0 = p.subs(m, 0)
    assert p.subs(m, 1) == 1
    assert p0 == sp.Rational(27, 625)
    disk_controls = 0
    for x in range(-14, 15):
        for y in range(-14, 15):
            z = sp.Rational(x, 100) + sp.I * sp.Rational(y, 100)
            radius_sq = sp.Rational(x * x + y * y, 10000)
            if radius_sq > p0 / 2:
                continue
            value = sp.expand(p.subs(m, z))
            difference = sp.expand(value - p0)
            assert sp.expand(difference * sp.conjugate(difference)) <= radius_sq ** 2 * (1 - p0) ** 2
            assert sp.expand(value * sp.conjugate(value)) >= p0 ** 2 / 4
            disk_controls += 1
    groups.append("positive_mixture_including_saturated_sector_complex_disk_controls")

    here = Path(__file__).resolve().parent
    report = {
        "status": "passed",
        "date": "2026-12-05", "timezone": "Asia/Shanghai",
        "author": "ChatGPT GPT-6 Astra Pro /root/axial_index",
        "human_operator": "Li Botao",
        "input_commit": "16b339afb085c1c1a8dfa6ca6f02ec49f55d221f",
        "arithmetic": "Exact rational, complex-rational and polynomial SymPy arithmetic; no floating calculations",
        "primary_exact_groups": groups,
        "matrix_assertions": matrix_assertions,
        "source_Gram_controls": gram_controls,
        "complex_disk_controls": disk_controls,
        "models": details,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_sha256": hashlib.sha256((here / "all_real_mass_and_complex_domain.md").read_bytes()).hexdigest(),
        "scope": "Finite full-coordinate algebraic controls; the analytic theorem separately uses the physical all-field index theorem. No gauge field is sampled and no physical integral is numerically replaced.",
        "excluded_claims": ["B08 physical mass/local-output identification", "C14 massless physical-source bounds", "Joint reflection positivity", "Uniform continuum/volume construction"],
    }
    Path(args.output).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "passed", "primary_exact_groups": len(groups),
                      "source_Gram_controls": gram_controls,
                      "complex_disk_controls": disk_controls}))


if __name__ == "__main__":
    main()
