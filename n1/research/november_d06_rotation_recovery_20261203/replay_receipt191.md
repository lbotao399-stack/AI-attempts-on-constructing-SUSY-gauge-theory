# R191 replay receipt

- Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and local Mathlib, strict `lake env lean -t0 -DwarningAsError=true <absolute path>/TrimmedPaths191.lean` exited 0. Six finite declarations print standard propext, Classical.choice and Quot.sound only; no sorryAx. These are algebra guards, not a formal proof of the interacting path gap or physical covariance.
- Exact `python3 -I -B verify_trimmed_paths191.py` exited 0: 28 layouts with wrapping and nondivisible intervals, 1,902,720 true fine faces, 1,786 unique genuine shared faces, 2,064 Dirichlet path inequalities, 3,030 invariant weighted gauge-bond checks, 630 exact binomial–Chebyshev coefficient evaluations, 612 power guards and 140 physical power budgets (including the rejected 9/5 exponent).
- Native independent reviewers and precise reviewed text in [independent_review191.md](independent_review191.md). Index generator and --check passed on the staged branch inventory; no coordination or ledger edits.
