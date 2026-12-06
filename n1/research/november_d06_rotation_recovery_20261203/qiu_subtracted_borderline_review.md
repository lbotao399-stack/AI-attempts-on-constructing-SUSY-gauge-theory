# Independent conditional borderline theorem audit and replay

Input f47c0110bb300c107dd35aa519d5fcbd4223c428, Wilson D06 Issue #300 / PR #303. Human Renko6626; native ChatGPT Astra fresh_scope_audit developed the signed once-subtracted coefficient elimination, parent derived polynomial shell classification, independent native Astra proof_audit checked both the stronger one-diagonal-family proof and the full-diagonal descending alternative. No Codex.

Disposition: **PASS as conditional mathematics**. The reviewer checked tensor interpolation, the symmetric-polynomial basis and coefficient elimination, all cut-sign leading factors, positive-axis patching via t->0 before inversion (avoids circular assumption that shifted cuts start at zero), rebase and recursive division at the removable root, integrability of the resulting signed measure, monotone convergence and residual diagonal sign. No actual physical Wilson limit, UV growth, or diagonal positivity is supplied. This resolves the remaining conditional analytic borderline of the previous Qiu note only.

## Replay

Python `python -I -B check_qiu_borderline.py`: 2335 exact elementary-symmetric, cut-sign, quotient and UV-triangular controls passed.

Lean 4.36.0 with Mathlib, `lake env lean -t0 -DwarningAsError=true /absolute/path/QiuBorderlineAlgebra.lean`: exit 0, eight algebraic declarations, printed axioms propext, Classical.choice, Quot.sound only; no warnings, sorryAx or custom axioms. The analytic classification, boundary-value measure theory and convergence arguments are written proofs, not formally expressed in Lean.
47c94ee13b134b19404a3389c53c7bc1b691b4afb22ccda14a37735b6a8901d1  qiu_subtracted_borderline.md
6fcc07162b45894fb91b3ef0df880edcd029a71d06b5c1ff2c0d2a83db829524  QiuBorderlineAlgebra.lean
3d273886b65acd94d5b7316c674cff6a4aa57ccf87f34841e46a084dc580d3bf  check_qiu_borderline.py
