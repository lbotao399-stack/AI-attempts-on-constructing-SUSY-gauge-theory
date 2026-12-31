# Independent AI review of the P10 startup-shell packet

Review date: 1 December 2026, Asia/Shanghai.
Reviewer: `/root/independent_review`, ChatGPT GPT-6 Astra Pro, under Guo
Shaoyang's authorization. This is a distinct internal AI review, not external
human refereeing or machine-checked formal verification. The reviewer did not
author the two research notes or the main shell/rank verifiers. The separately
attributed `verify_shaoyang_p10_review.py` contains this reviewer's independent
finite controls.

## Reviewed revision and result

Exact science commit: `28f4b9e8ac60809c3edecb7eb93916859aede0e8`.
Input main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Route: Wilson–Majorana. Tasks: cliff40-06 / Issue 140 and cliff40-14 /
Issue 148. Frozen C16 criterion is unchanged. Both live issues were read and
remain owned by `lbotao399-stack`; this review makes no ownership change.

**Result: no unresolved mathematical objection was found to the bounded
statements at this revision.** The packet is suitable for a draft research
PR with its stated hypotheses and exclusions. It proves finite, supported
coarse-gauge jets of a literal first-shell integral for any given ratio-three
StepData satisfying the inherited `Branches` hypothesis. It does not construct
such a branch witness or prove admission of that step by the UV calendar.

The later signed statement is explicitly conditional on its actual nonzero
body denominator and absolute coefficient integrals. The directional signed
curvature comparison is not identified with a closed running-coupling reset.
The frozen C16 acceptance conditions remain open.

All six working-tree files were compared byte for byte with the science commit
before the final independent replay. Their exact Git blobs are:

| File in this directory | Git blob at the reviewed science commit |
|---|---|
| `shaoyang_p10_startup_shell.md` | `1d9e5e4014098e8c1d85c550151ccf37bbb9a652` |
| `shaoyang_p10_local_rank.md` | `140e5f15ea4a2b580b9aa2413c010e68f98a264a` |
| `shaoyang_p10_sources.json` | `6252b003a9c0f286990cd898a61112d75e41f5d0` |
| `verify_shaoyang_p10_shell.py` | `f9af21352f082094ec2d60d02b0fc0affaffaf0f` |
| `verify_shaoyang_p10_rank.py` | `cbcf034e37b248a8af5304827e0a15e6777525b3` |
| `verify_shaoyang_p10_review.py` | `29adfa5b1630d67229df2d64fd06263a4553ff41` |

The corresponding SHA-256 digests are:

```text
6190712a697b2e3a583253e27a1b4ca3cd518df549e971a67abebdfae143e14e  shaoyang_p10_startup_shell.md
fd46d8fd712fdacefc7639f3e088c4e9593867c5cab3965f6528bdffabf2c71a  shaoyang_p10_local_rank.md
d9883b273d47cb9d151d457c8c0fceeb1f9ab1fcad4302f43ce991ace66a476e  shaoyang_p10_sources.json
85e5dc0bc3060b47a8d1b8660660bee049ee193cabfaef017e63bbbbdc536427  verify_shaoyang_p10_shell.py
13a72c19726b3ac6b45b5e5df77815c1e123b9358af717d077d2b07b9aa1605b  verify_shaoyang_p10_rank.py
932b5e77537041d6b64bbec14c1404b774691eaeaef800f9f9dcc2d2c3bf866c  verify_shaoyang_p10_review.py
```

## Independent source checks

The reviewer read the root AGENTS, COORDINATION, CONTRIBUTING and n1/AGENTS
rules, the C16 catalog entry and milestone workflow, the physical source/gap
notes, the two complete P10 proofs, the provenance manifest, and the full main
shell verifier. The imported gap and normalization are used as attributed
upstream theorems; this review does not re-prove every upstream result.

The following October definitions were independently fetched through the
authorized RDC connection at
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`:

- `submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean`,
  Git blob `9db6c958d7502f354bb0562cec862ac6b7fd2364`: price is normalized
  real trace, `1-ReTr/repDim`. The SU(2) defining-representation specialization
  is therefore `1-Tr/2`; the separate Frobenius chord does not change the
  derivative constants used here.
- `submissions/openai-20261028/submission/YM/RG/Block.lean`,
  Git blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad`: prediction and likelihood
  depend only on fine fields and tags. The displayed product noise contains
  all coarse-field dependence. Its Haar normalizer is independent of the
  coarse field, and the likelihoods sum to one under the original hypothesis.
- `submissions/openai-20261028/submission/YM/RG/Patch.lean`,
  Git blob `1ba0ee683120d9355e9501b8139a31e8b8b752b8`: ratio three is permitted
  by the shape definition, but `Branches` remains a proof obligation comprising
  frame uniqueness, predictor uniqueness and nonempty axial fallback.

Their complete bytes, Git blob hashes, SHA-256 digests and byte counts were
independently recomputed against the source manifest; all three passed
(RDC process 43897). The physical coefficient-three kernel, the centered
all-shortest-path average, the original eta-eta contact and the distinction
between a positive lifted body and the final physical Pfaffian were checked
against the repository's W2 source formulas.

## Mathematical review

1. **Actual coarse dependence.** The ordered product chart bounds the complete
   exponential noise ratio before gauge integration. The proof does not
   differentiate fine-field tag choices or infer a higher derivative from
   a gap or finitely many matched jets. Its use of dominated holomorphic
   integration is justified by the uniform ratio bound and the stated finite
   absolute integrals. The declared product order realizes the stated ordered
   left-derivative convention.

2. **Signed normalization and sources.** Section 2 keeps the raw source
   polynomial separate from its scalar body. Its tau and sigma integrals
   retain zero-body points with nonzero saturated coefficients. The resulting
   body margin and source norm follow directly from total variation. The
   finite nilpotent logarithm includes every source degree, and the additional
   small-source bound is a majorant, not a source truncation.

3. **First interacting output.** The imported accretive gap proves the stated
   partial-body lower bound on the signed mass cap. The actual Wilson density,
   every tag, both physical normalizations, all twelve spin/color coordinates
   and all original Grassmann source rows remain. The cap on P prices its
   coarse-coarse, mixed and original-source contact terms. The generated
   interaction estimate follows by separating the expectation of
   `exp(P)-1-P` from the remaining logarithm powers. The claimed bound
   `-log(1-q)-T*p` is valid and nonnegative. The generated bilinear bound also
   holds without assuming that the centered Q is a coisometry.

4. **Signed curvature comparison.** Equations (15)--(21) retain the seagull,
   covariance and squared-mean denominator term. Positivity is used only for
   the first-shell partial law. The stronger one-link bound (17a) follows from
   `c^2+d^2<=1` and minimization of `a^2*x^2+a*x-a^2` on [-1,1]; its threshold
   a=1/2 and constants are correct. The TV comparison uses the full correlated
   density ratio f/E(f), and the factor 4 in its variance bound is justified
   by interpolation of probability laws. No independence assumption appears.

5. **Local rank supplement.** The rank estimate pays both directed Wilson
   hopping blocks and both terms of the changed `Q^T Q`. The trace-series
   inequality holds for nonnormal complex matrices as well. The complex
   displacement bounds both link orientations and uses transpose, not
   conjugate transpose. The rank-24 fixture keeps the full spin/color
   multiplicity and all shortest paths. Its large endpoint displacement is
   correctly excluded from the small-q determinant claim.

6. **Limits of the conclusion.** Supported operator/source jets do not supply
   the marked-tree norm, winding control, joint spatial summation, small
   momentum coefficient extraction or coupled reset. The paper now holds
   beta, mass, penalty, StepData and source rows fixed in gauge derivatives,
   and places the literal curl test at the flat coarse base. It explicitly
   separates ordinary commuting-source radii and final physical signed
   normalization. These restrictions are necessary, not optional caveats.

## Exact independent replay

From the repository root, the reviewer executed on the authorized
MacBook-Pro-3.local RDC device:

```sh
python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_shell.py
python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_rank.py
python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_review.py
```

All three commands exited zero in the final exact-byte replay (RDC process
42551). The scientific claims are supplied by the written arguments, not by
promoting these finite computations into uniformity theorems.

| Executed check | Observed result |
|---|---|
| Main shell verifier | PASS; 510 ordered noncommuting coefficients; 13 omission/failure controls detected |
| Complete-source algebra | Twelve spin/color coordinates and 24 external generators retained by the stated factorization; no claimed enumeration of 2^24 monomials |
| NonGaussian high-degree control | Sixth scalar cumulant 7/497664; degree-twelve all-chi interaction coefficient 21/2048, nonzero |
| Actual lattice rank fixture | Rank 24; deleting the Q variation gives rank 8; changed row norm squared 175/243 and row inner product 61/81 |
| Independent review controls | 2,187 exact rational curvature/TV comparisons; four coefficient-three Gaussian completions; contact and variance omission detected |
| Independent signed control | Hessians 8, 24, 80, 440 at epsilon=1/2, 1/3, 1/5, 1/11, demonstrating the denominator cost |

The reviewer's Gaussian control uses one Majorana pair and every coefficient
in its coarse/source algebra, with a tracked rational rescaling for checking.
The main verifier supplies the separate full-spin/color factorized fixture.
Neither atomic-mixture calculation is represented as a Wilson Haar integral.
The rank fixture is a pointwise physical lattice computation; it is not an
evaluation of the full gauge-averaged determinant.

## Resolved questions and remaining gates

Review requests addressed in the pinned revision were: distinguish partial
and final physical normalization; preserve zero-body saturated contributions
through the inverse-free formulation; fix the parameters held constant in
gauge derivatives; state the flat-base curvature normalization; retain the
original `Branches` assumption without claiming a new calendar witness;
and link the rank note to its delivered reproducible command. No unresolved
objection to the resulting finite-shell claims remains from this review.

This review does not close C16 or either live task. Missing inputs include
spatially summed connected score correlations, lifted spatial moments and
winding costs, the actual reference lattice-shell remainder and extraction,
small correlated f fluctuations, later signed/source denominators, the
physical Ward mass condition, wavefunction/reset inequalities and next-input
admission. It does not certify GitHub required checks or merge permissions.
Publication and any later integration remain separate from this mathematical
scope review; no score, criterion or ownership change is recommended here.
