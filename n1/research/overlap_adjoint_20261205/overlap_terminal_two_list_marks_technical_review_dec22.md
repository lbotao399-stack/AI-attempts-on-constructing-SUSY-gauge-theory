# Independent technical review: terminal two-list marks

Reviewer: OpenAI Codex `/root/bounded_mark_technical_review`  
Date: 22 December 2026 UTC  
Artifact: `overlap_terminal_two_list_marks_dec22.md` and its checker  
Verdict: **PASS**

The reviewer replayed

```text
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_terminal_two_list_marks_dec22.py
PASS 32190 checks
```

The multiaffine positivity and single-pair identities, exact empty-list
ratio, Cauchy--Schwarz and Jensen directions, fixed-resolution implication,
and treatment of image labels were checked.  In particular, on positive top
weight a vacuum-null field has vanishing degree-zero and degree-one
coefficients and therefore has at least two marks; it does not force a
specified label unless that label belongs to every surviving subset.

The reviewer also checked the scale-invariant condition
`W E_b C_w <= (1-epsilon)^2`, the nested conditional-variance identity
including the variance of discarded means, and the weighted Minkowski
comparison.  The checker exercises a nonzero fine conditional variance,
discarded-mean variance and coarse predictor term.  It separately verifies
the physical constants `c_b`, `t_b`, `b c_b t_b = 1`, the `c_b^n` top-density
factor, and the epsilon-to-normalization implication.

No remaining technical correction was requested.  This review does not
assert the missing uniform collision estimate or any gate, trajectory,
interacting-limit, ledger, or score conclusion.
