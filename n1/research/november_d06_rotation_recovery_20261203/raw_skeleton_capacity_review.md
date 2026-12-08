# Independent native review and finite replay: thin-skeleton capacity

Input `b70747d5a6fa9e1e015883f16f6c69e0578161d0` (PR #303 for Issue #300). Human operator Renko6626. Author: OpenAI Dot GPT native Astra astra_measure and root; separately attributed native Astra proof_audit (mathematics), fresh_scope_audit (November donor/source) and astra_exact (finite Lean and exact tests). AI review, not human refereeing or formal verification of the analytic theorem. No Codex was launched.

## Mathematics and scope

Independent proof_audit PASS for the actual flat AP Wilson matrix gap and continuation of real Pfaffian orientation, original Hessian derivative and locality, gauge-gradient nullity and cutoff affine row sum, symmetric real-space Hessian identity, product-Haar coarse disintegration, zero mean and transverse constrained tangents, exact shifted-grid character orthogonality, gradient cost, full real subspace dimension, and asymptotic failure of the requested beta/ell² potential-Hessian bound. The real-space row argument avoids any ambiguity about the AP seam or link-midpoint Fourier phases. The reviewer expressly required the original positive neighborhood without assuming the identity field is no-mark; conditional *numerator* relative Haar without dividing by a signed conditional denominator; only one-sided eigenvalue count (possibly negative), not a count of small absolute eigenvalues; continuity in the same free-link chart, not nearby gauge-transverse quotients; no implied Poincare, Ricci curvature, probability-typical mixing, or physical scalar covariance estimate. The final exact written text was independently reread and approved at the SHA256 below; the reviewer verified the Lean/Python byte hashes without claiming to rerun them on that final read. These are in the proof.

Separate fresh_scope_audit independently read donor PR #268 exact delta and the immutable QCD source declarations listed in section 6. Both new donor files are overlap-only. It verified that the QCD angular propagation requires all derivative descendants and pointwise regularity, not merely scalar axis parity; no current actual Wilson supplier. The upstream Lean projects were inspected by source, not built.

## Root reproducibility

Actual toolchain: Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib installed in the local audit workspace; Python 3.12.16, SymPy 1.14.0. This is a standalone helper replay with the available toolchain, not a claim to have rebuilt the repository's pinned upstream project. astra_exact compiled its nine finite declarations independently from stdin, then root compiled the final published helper with a separately written symmetric row identity. Exact commands (using the local workspace installation and local copies of the files):

```sh
ROOT="$PWD"
cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/d06_round76/CoarseCapacityAlgebra.lean"
cd "$ROOT"
python3 -I -B d06_round76/verify_coarse_capacity.py
```

Lean exit 0, no warnings. All nine declarations (`symmetric_hessian`, `shift_square`, `periodic_hessian`, `mask_difference`, `square_split`, `mask_gradient_bound`, `path_cauchy`, `wilson_dispersion`, `capacity_ratio`) print only `propext, Classical.choice, Quot.sound`, no sorryAx or custom axioms. They check finite algebra and path inequalities; the analytic gap and CT, gauge invariance, disintegration, spectral sampling and continuum scaling arguments are the written proof.

Root final Python exit 0:

```
mask witnesses, sites, gradients, path inequalities (36, 34176, 136704, 277)
cyclotomic no-alias sums, frequency-pair Gram checks (336, 152544)
row Hessians 320 dispersion and ratio each 500 floor bands 279
inhomogeneous symmetric row Hessians 320
```

325,992 counted exact finite controls (sum of the printed categories; not independent proof obligations). The program uses fractions, integers and exact cyclotomic polynomial reduction, not numerical Fourier evaluation. The final file adds 320 inhomogeneous symmetric row checks to the independently tested astra_exact program.

SHA256 of the final replayed payloads:

- `raw_skeleton_capacity.md`: `086910ad31ff9914ad8208893bc1c637dfa26a60f1e49dd3262c4446cf980fef`
- `CoarseCapacityAlgebra.lean`: `4fc9548a29b208ff4161788abf8d7c3bf896ae836714c47869acdd2b5fd28593`
- `verify_coarse_capacity.py`: `6427e46b5d586294887f91a353fa6895f1babbaa94b4e1060e35ac372366cc75`

This certifies a specific technical obstruction to uniform potential-Hessian stiffness on raw line fibers, not a global G obstruction, not a tuned history, not failure of SYM or D06 and not milestone or credit change.
