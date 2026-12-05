#!/usr/bin/env python3
"""Exact complete-polynomial controls for the finite contact-density note."""

import argparse
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path

import sympy as sp


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled.")
    here = Path(__file__).resolve().parent
    helper = here / "check_retained_density_reduction.py"
    spec = importlib.util.spec_from_file_location("retained_exact_pf", helper)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    pf = module.pf

    j = sp.Matrix([[0, 1], [-1, 0]])
    chir4 = sp.diag(1, 1, -1, -1)
    c4 = -sp.diag(j, j) * chir4
    c = sp.kronecker_product(c4, sp.eye(2))
    chir = sp.kronecker_product(chir4, sp.eye(2))
    gamma = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                       [1, 0, 0, 0], [0, 1, 0, 0]])
    n = c.rows
    one = sp.eye(n)
    zero = sp.zeros(n)
    models = [
        ("nonreal_index_zero", sp.Rational(9, 25) * one
         + sp.Rational(12, 25) * sp.kronecker_product(gamma, j)),
        ("all_physical_zero_modes", zero),
        ("all_cutoff_modes", one),
        ("index_four", sp.diag(0, 0, 0, 0, 1, 1, 1, 1)),
    ]
    assert (sp.I * chir).det() == 1
    assert (sp.I * chir).T * c * (sp.I * chir) == -c
    checks = 2
    coefficients = 0
    records = []
    for name, d in models:
        complete = (c * d).row_join(-one).row_join(zero)
        complete = complete.col_join(one.row_join(-c.inv()).row_join(one))
        complete = complete.col_join(zero.row_join(-one).row_join(zero))
        assert complete + complete.T == sp.zeros(3 * n)
        checks += 1
        body = pf(complete[:2 * n, :2 * n])
        assert body == pf(c * (one - d))
        assert body >= 0
        checks += 2
        nonzero = []
        for degree in range(n + 1):
            for subset in itertools.combinations(range(n), degree):
                if degree % 2:
                    value = sp.Integer(0)
                else:
                    selected = list(range(2 * n)) + [2 * n + i for i in subset]
                    value = pf(complete.extract(selected, selected))
                assert not value.has(sp.Float)
                phase = sp.prod(sp.I * chir[i, i] for i in subset)
                assert sp.expand((phase - 1) * value) == 0
                checks += 2
                coefficients += 1
                if value:
                    nonzero.append({"indices": list(subset), "coefficient": str(value)})
        records.append({"model": name, "dimension": n,
                        "body": str(body), "nonzero_coefficients": nonzero})

    # Verify the free quotient without taking a numerical limit or selecting
    # a numerical square-root branch. The physical branch is positive.
    a, s, r = sp.symbols("a s r", real=True)
    numerator = sp.expand(s * (r + a + sp.I * s)
                          - sp.I * (r + a) * (r - a - sp.I * s))
    assert sp.expand(numerator.subs(r ** 2, a ** 2 + s ** 2)) == 0
    x = sp.Symbol("x", real=True)
    assert sp.expand((5 - 4 * x) - (2 - x) ** 2 - (1 - x ** 2)) == 0
    checks += 2
    report = {
        "status": "passed", "date": "2026-12-05", "timezone": "Asia/Shanghai",
        "author": "ChatGPT GPT-6 Astra Pro /root/axial_index", "human_operator": "Li Botao",
        "arithmetic": "Exact rational and polynomial SymPy; floats explicitly excluded",
        "checks": checks, "complete_contact_density_coefficients": coefficients,
        "models": records,
        "scope": "Finite full-coordinate algebraic controls; positivity of the original full gauge integral uses the analytic free-AP open-patch proof",
        "excluded_claims": ["C13 local joint action", "Uniform conditional inverse body", "B08 full mass identification"],
        "proof_sha256": hashlib.sha256((here / "positive_contact_body_and_locality_boundary.md").read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "helper_sha256": hashlib.sha256(helper.read_bytes()).hexdigest(),
    }
    Path(args.output).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "passed", "checks": checks,
                      "complete_contact_density_coefficients": coefficients}))


if __name__ == "__main__":
    main()
