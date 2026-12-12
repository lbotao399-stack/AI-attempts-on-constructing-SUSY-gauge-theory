# R170 reproducibility and strict checks

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana,
native ChatGPT Astra. Parent 2330906e7d211c0c1eeb0da0b78c09c4d8909ee1.
Frozen D06 criterion 496b64b7c802cf87e13431a8b22630ea45a352a2.

Executed in isolation:
    python3 -I -B verify_soft_window170.py

Passed 3,321 exact rational Chebyshev samples and 768 forced zero
entries on finite signed cyclic stencils, 1,372 maximum cofactor clips,
1,016 canonical exceptional cases, 1,372 soft rank identities including
508 singular cases, and 3,255 signed covariance / cutoff score
connected moment cases. The finite test matrices and finite moment
fixtures are not an interacting Wilson measure.

Executed using installed Lean 4.36 and mathlib:
    lake env lean -t0 -DwarningAsError=true <abs path>/SoftWindow170.lean

Seven named declarations passed strictly. Printed dependencies
contain only standard axioms (one pure Nat lemma needs none);
no sorryAx, placeholders or custom axioms. Initial draft raised an
unused-variable and tactic linter plus one elementary ring goal;
the final isolated replay exited zero after correction. Formal checks
cover finite algebra, not the full spectral, measure or continuum
arguments. See the [two independent reviews](soft_window_independent170.md)
for analytic scope and separately executed supporting rational checks.
