# Executed evidence and handoff

Human operator Guo Shaoyang; author OpenAI Codex (GPT-6).
Read latest issues #14/#145, parent #119 and umbrella #134, open PR list,
AGENTS.md, COORDINATION.md, CONTRIBUTING.md, AGENT_BRIEFING.md and research
INDEX before writing. #14 remains owned by lbotao399-stack; #145 was unassigned.
No ownership change. Existing #80/#161/#183/#189/#192/#194/#198 contributions
are reused at current main, not overwritten. The independent increment here
is the separated radius-preserving defect budget, finite-rank saturation
invoice, and weighted low-mode test, not a new claim to their root/sign proofs.

Input/main verified with `git rev-parse HEAD` and `git ls-remote origin
refs/heads/main`: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
Independent checkout `/tmp/shaoyang-susy-20261201-05`, branch
`shaoyang-susy-20261201-05`. Output commit is recorded in Git history and the
PR head; source files and outputs are hashed in `manifest.json`.

## Actual commands and results

All paths below are relative to repository root unless a working directory is
specified. CPU only; no physical gauge integration or GPU computation.

1. `python3 -I -B n1/research/cliff40_20261126/11/shaoyang_negative_common_domain/verify_budget.py`
   passed 1,280 exact complementary-minor perturbation checks and 384 exact
   spectral-envelope checks. Detailed output: `results.json`. The correlated
   auxiliary mixture has a=21/32, s=1/16, b=9/32, Z=3/8 and Z_M/Z=23/12.
   A second mixture has a=b=1 and Z=0 despite finite absolute/source envelopes.
   These are algebraic controls, not Wilson probabilities.
2. `OPENBLAS_NUM_THREADS=1 /Users/guoshaoyang/miniconda3/bin/python -I -B n1/research/stage45_20261128/verify_signed_schur.py`
   passed: 20,736 Fourier blocks, eight retained modes,
   min(W-tI)=-4.2307908191e-06, min(Re S)=9.7868434202e-06,
   max local h=2.846222054. NumPy emitted divide/overflow/invalid matmul
   warnings; the printed results are finite and final assertions passed.
   This remains a floating-point illustration, not a rigorous numerical
   enclosure. Exact tests in items 1,3,4,6 do not depend on these BLAS calls.
3. `python3 -I -B n1/research/stage45_october_clipped_sources_20261128/verify_clipped_ordered_sources.py`
   passed 1,024 exact ordered sparse-source coefficients, one negative-body
   fixture and one nonzero singular saturation; exact zero-capable tag cut
   factorization; correlated excursion moment 11/8.
4. `python3 -I -B n1/research/stage45_october_conditional_mass_sign_20261128/verify_history_positive_mass_shift.py`
   passed 39,366 oriented plaquettes, incidence six, 118,584 free occurrences;
   toy energy 854/405>=7/10. This does not numerically evaluate alpha_k.
5. From `n1/research/stage45_wilson_homogeneous_sign_20261128/`:
   `OPENBLAS_NUM_THREADS=1 /Users/guoshaoyang/miniconda3/bin/python -B certify_exact_log_mass.py`
   passed: nonzero common-link-scaling mass derivative 88 modulo 109.
   This is only the exact derivative ingredient of the inherited asymptotic
   negative-sign theorem, not an independent replay of that entire proof.
6. From the same directory:
   `OPENBLAS_NUM_THREADS=1 /Users/guoshaoyang/miniconda3/bin/python -I -B verify_homogeneous_sign.py`
   passed at N=432, t=0.00009820671690445, maximum fundamental plaquette
   distance 0.000142195316. All 34 exact Hermitian inertia checks passed;
   the (1,2,0,0) representative has inertia five instead of six, yielding
   a negative full oriented thermal Wilson adjoint Majorana Pfaffian.
   This is the original physical field counterexample to pointwise positivity,
   not a new integrated counterexample or the conditional tuned root.

## Failed alternatives and limits

System `python3` had no NumPy (`ModuleNotFoundError`); used existing miniconda
Python with NumPy 2.2.6 and SciPy 1.15.3 without installing dependencies.
A presumed README in two inherited packets did not exist; exact filenames
were resolved with directory listing. Neither failure changed the source.

The initial plan to identify an actual unconditioned tuned trajectory failed
at the source audit: only the fixed-terminal scalar root is supplied here.
The result therefore keeps this as an explicit missing implication. A
near-zero/sign split based on one bad-event probability would discard the
separate saturation invoice; equations (1)–(7) are the replacement.
No missing constants were fitted or guessed. No test is a physical expectation
bound. In particular the same-radius ordinary-source result has not paid
all retained physical composite/contact budgets; the exact row and contact
convolution must still be inserted before #145 acceptance.

Next: certify a,s,b on the actual clipped conditional law at its scalar root,
then establish the physical Ward-root/domain comparison. Distinct internal
AI review is in REVIEW.md; no external referee or Lean proof is claimed.

## Publication

Science/output commit: `b172662cc719ca6b70cac650c1fd9a39647364c5`.
Draft PR: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/246
Target main; remote publication succeeded. A metadata-only follow-up records
this immutable science SHA and PR link; its own SHA is the PR head. No merge.
