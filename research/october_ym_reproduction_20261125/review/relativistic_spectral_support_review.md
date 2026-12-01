# Independent review: absolute-frequency spectral support

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Human operator: Li Botao. Date: 25 November 2026.
Task: `october-pure-reproduction`, issue 112.

## Decision and exact bindings

**Accepted within the stated source-mathematical scope.** I independently
read the complete frozen note and the critical original source bodies,
checked the Fourier sign and normalization, the simultaneous varying-test
limit, the support-preserving Schwartz approximation, the full Lorentz
transport, and the exact suffix-momentum conclusion. No mathematical
discrepancy remains in the frozen text.

| Artifact | SHA-256 |
|---|---|
| [Reviewed derivation](../understanding/relativistic_spectral_support_derivation.md) | `4e6a864616d5b0400d2386f8019a0c969bbcaf33e2fb23b0feb908c1ed099464` |
| [Reviewed registry](../understanding/relativistic_spectral_support_source_registry.json) | `bb9f13086607a94d932a3e37b2429143d457157fda57abcd821f9bdbe4b9983e` |
| [Author registry receipt](../understanding/relativistic_spectral_support_registry_check.json) | `2321385e97f0303c641fc176d17558637256be5dceb88b9f062dcdfaba09b9e9` |
| [Independent registry receipt](relativistic_spectral_support_registry_independent_check.json) | `2321385e97f0303c641fc176d17558637256be5dceb88b9f062dcdfaba09b9e9` |

The committee pin is
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
The standalone comparison pin is
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The Mathlib input remains
`81a5d257c8e410db227a6665ed08f64fea08e997`.

The independent checker passes **28 files, 318 declaration locations,
28 standalone byte comparisons, and 190 declared references**. The
registry records 191 direct bodies, 122 definitions or contracts, and
5 imported boundaries. Its output is byte-identical to the author's
receipt. These counts describe the selective registry. They are not
a count of new Lean proofs or a certification of semantic dependencies.

## Independent source reading

I read the whole frozen note, all of `Work/C05.lean` and
`Work/C06.lean`, and the critical supporting implementations in
`Distribution/Tests.lean`, `Shift/Sol.lean`, `Shift/Cut.lean`,
`Spark/Limit.lean`, `Shift/Closing.lean`, `Mink/Lorentz.lean`,
`Mink/Boost.lean` and `Mink/Geometry.lean`. I checked the relevant
`Probe.size`, `via` and `tendN` bodies in `Distribution/Product.lean`,
the actual `weight`, `clock`, `beam` and `toll` interfaces and formulas
in `Shift/Ridge.lean` and `Shift/Osc.lean`, and full-product measure
preservation in `Mink/Poincare.lean`.

The assembly was checked against the C05/C06 contracts in
`Bid/Corners.lean`, `Integrated.reconstructionArcs`, the original
`Rhythm` and `Lights` records in `Org/Theatre.lean`,
`Next/BOUNDARY/Stage.lean`, and `Bid.cones` in `Bid/Tar.lean`.
This review does not assert that every transitive library proof or
every declaration registered for context was independently
reconstructed here. The boundaries below are retained.

## 1. Whole joint tests and exact Fourier convention

The note retains the source's complete `Points n` and its complex
Schwartz space. Test evaluation by `Distn` is complex linear and has
no conjugation. The entire real derivative is measured by its
continuous multilinear operator norm in each `Probe.size i j`.

I checked the scaling by `Probe.collapse` against the underlying
Fourier convention. The resulting kernel is
\(\exp(-i\langle b,p\rangle_{\mathbb R})\), with inverse normalization
\((2\pi)^{-4n}\). The dimension is that of all original spacetime
positions. The transform of a distribution is its evaluation on
`Probe.hat`. The note does not insert an additional Fourier factor
into C05. [Tests] [Product]

The distinction between strict and weak ordering of all heights is
correct. Neither `east` nor `sunrise` requires positive absolute
height. This matters both for the fixed strict offset used later
and for the constant negative-height test that forces zero total
momentum. [Ridge] [Closing]

## 2. Varying-test convergence and the derivative cancellation

The uniform bound needed by `C05.tendsto_psi` is the continuous
finite-Taylor functional `toll` on the complete test space. The
frozen formula explicitly evaluates the source coefficient
\(\|\operatorname{coal}(1,j)\|=1/j!\). It preserves both the terms
through order \(m\) and the separate order-\(m+1\) remainder.
It does not postulate a bounded Schwartz norm.

For a varying full test, subtracting the fixed test gives the exact
pairing with their difference. The `toll` of that difference tends to
zero. Only eventual strictness is required; the constants are chosen
for the fixed complete word before the heights vary. [Osc] [C05]

I checked the compact-support argument in `smooth_jets` and the
finite-cover proof in `Spark.packing`. Joint convergence of each
complete derivative is uniform on the one common compact support.
Outside it, every derivative vanishes locally. The resulting weighted
bounds control every Schwartz seminorm.

For the exponential family, the original `dslope exp 0` supplies a
smooth divided difference also at the diagonal. Its limiting value
is the complete linear frequency pairing times the original lifted
test. This verifies the all-seminorm slope, including at zero,
rather than merely pointwise differentiation. [SparkLimit] [C05]

The source's `clock` contains \(-i\), and the differentiated
negative Fourier kernel supplies a second \(-i\). Therefore
`clock_hat` has the stated minus sign. The \(2\pi\) factor in the
library transform is canceled by the derivative of `collapse`.

In `C05.answer` the varying-test term and the height-derivative term
are equal with opposite signs. Their sum is exactly zero at every
positive parameter. Constancy on the positive interval and the
existing boundary at zero give `F.during W` for the same original
boundary witness. Compact support of the frequency test is retained
in each use of exponential multiplication. [C05] [Sol]

## 3. Full Schwartz decay and the strict offset

I checked the full multilinear exponential derivative estimate in C06,
its finite Leibniz sum, and the source's treatment outside the closed
support. The note retains the binomial coefficient and the exact
factors \(e^{-t}(t\|L\|)^l\) in each seminorm. Every term in the finite
sum tends to zero.

For a weakly ordered height, the source adds `rate n` before using
C05. Every increasing pair then has gap at least one for all
nonnegative ray parameters. The fixed exponential multiplier from
`rate n` preserves compact support. The remaining exponential factor
decays on the separating patch.

The `beam` estimate is consequently applied with exactly \(k=1\).
Continuity of `hat` and `weight` sends its right-hand side to zero,
while the Fourier-distribution value on the left is independent of
the parameter. This proves exact vanishing. The argument also
respects the vacuous strict-order conditions at arities zero and
one. [C06] [Ridge]

## 4. Support-preserving cutoff and distribution support

I checked the complete `Shift.Cut` construction, including `stall`,
`keeper`, `cap`, `persistent`, `from_compact`, the finite-cover
subtraction, `general_open`, and `due`.

The cutoff has inner radius one and outer radius two before the
source dilation. Its multiplication preserves inclusion of the
closed support in the original support. The derivative bound uses
the full composition estimate `via` and a dilation of norm at most
one.

The extra power of the original position norm in `persistent` gives
the exact tail bound \(C/(k+1)\). On the inner open ball the difference
vanishes on a neighborhood, so all derivatives vanish there. The
single displayed constant in the note contains the original test
term and every Leibniz cutoff term. Thus convergence holds in every
Schwartz seminorm while preserving the support restriction.

The finite-cover proof subtracts the inner-one bump at each ball and
retains support in the original test support. It then removes the
entire compact cover. This justifies the support criterion used later;
the note does not replace it with an unsupported density assertion.
[Cut] [Product]

## 5. Exact half-space margin and full Lorentz transport

The source's separating scale is positive and sends the violating
pairing to **exactly \(-2\)**. This places the point inside the patch
with threshold \(-1\). Applying the vanishing and support criteria
gives `W.cone_tests` for all complete labels. [C06]

The group `Lorentz` is the original determinant-one,
Minkowski-form-preserving, forward-cone-preserving group.
I checked `dual_sent`, `dual_involution` and `dual_adjoint`
separately. They respectively supply the pairing identity, the
involution, and the inverse-transpose interpretation. No Euclidean
orthogonality of a Lorentz boost is assumed. [Lorentz]

The joint map `togetherL` acts on every insertion, and the original
product-volume proof gives measure preservation. The inverse in the
`Closing.turns` formula agrees with the actual whole-integral change
of variables. The note preserves the dual action and the complete
label transformation `K.rail`.

In `tents`, the transported test is supported outside the original
`half n` exactly when the initial support lies outside the required
preimage. The half-space theorem is applied to the transformed full
word; the covariance identifies its distribution value with that for
the original word. Intersecting over the original group gives the
literal `coneM`. Only `Urs.rotation` is used here; the separate
translation field is not silently used to supply a missing step.
[Closing] [Poincare]

## 6. The actual separating boost

I checked the complete original `Boost` construction, including the
full actions of `crossT` and `scalesT`, the addition law, inverse,
Minkowski-form identity, determinant proof, and both directions of
forward-cone preservation.

The source's time transformation has the positive-rapidity sign.
If the whole spatial norm exceeds the time, the identity member of
the group first ensures that time is nonnegative. The selected
hyperbolic tangent lies strictly between their ratio and one.
The negative-rapidity boost therefore makes the transformed time
strictly negative.

The note's formulas preserve the original unit spatial vector and
the whole spatial and time directions. The determinant argument
uses conjugacy to the inverse and the half-rapidity square to fix the
positive sign. Thus the separating map lies in the very group over
which `coneM` was defined. [Boost] [Geometry]

## 7. Complete suffix momenta and the explicit converse

The suffix includes every original momentum whose position index is
at least the given natural-number threshold. It is zero at and above
arity and commutes with the full Lorentz action.

The weakly increasing step heights give nonnegative time for each
suffix after every dual action. The original `from_half` then gives
the complete forward-cone condition. The constant height \(-1\),
together with the step at zero, gives zero time for the total suffix.
Because that complete suffix also lies in the forward cone, its
whole spatial vector vanishes. This is the source's zero total
momentum conclusion. [Closing] [Boost]

I independently checked the added finite telescoping converse.
For positive arity, each momentum receives coefficient
\(y(0)+\sum_{j=1}^{k}(y(j)-y(j-1))=y(k)\).
Zero total momentum removes the first term. Every remaining
coefficient is nonnegative, and each transformed suffix stays in the
forward cone. This proves every defining half-space inequality
after each dual action. At arity zero the sums are empty; suffixes
at thresholds at or above the arity are zero.

The note correctly labels this converse as an explicit mathematical
calculation, not an additional Lean theorem. Its arity-one and
arity-two consequences have the source's suffix orientation, fixed
by the Fourier sign. No relative-coordinate replacement is made.

## 8. Actual consumer and retained boundaries

I checked the actual bindings `cE` to C05 and `cF` to C06,
the construction of `Lights` from one `Rhythm` and the same
boundary, and `Stage.spectra` applying `tents` to
`Lights.rotates` and `Lights.braces`. Its conclusion is the
literal `Bid.cones W` contract. [Integrated] [Stage] [Theatre] [Tar]

The following remain explicit boundaries of this acceptance:

- The original C01–C04 strict-time and joint-boundary suppliers are
  covered by their separate reviewed unit; they are not transitively
  repeated here.
- The complete C07–C09 and A16 covariance producers, and the original
  spin representation, remain imported.
- Standard Schwartz, Fourier, smooth-bump, distribution, exponential
  and divided-difference libraries remain stated analytic inputs.
- Later full-tube, locality, common field-domain and field-reconstruction
  producers are outside this unit.
- Closed forward-cone support includes zero and the cone boundary.
  This calculation does not establish a positive spectral gap.

## Review changes and formal status

Before the freeze, I requested three local precision edits:
separating the roles of the three dual lemmas, defining the two
full boost operators before use, and identifying the toll formula
as the evaluation of the original coefficient norm. The author
incorporated these into the frozen note. The added introductions
of the original table, labels and boundary, and the explicit
\(4n\) Fourier dimension, are also consistent with the source.
No further edit to the frozen author files was required.

The independent checker performs whole-file hash comparison,
exact declaration-token/location checks, lexical negative controls
and reference-endpoint checks. It does not elaborate Lean, prove
the mathematics, certify dependency edges, or authenticate Git
history remotely.

No additional Lean command was issued for this review. The unchanged
original official replay was still in its fresh source build at the
separate [16:46:48 UTC passive observation](../replay/bootstrap/status_1646.json):
2,855 project modules, including 2,849 YM modules, had reported
completion; 60 warning lines and zero error lines were present.
Both subsequent audit queues had run zero commands. This bounded
acceptance is not an acceptance of the unfinished full replay or
of every later reconstruction obligation.

## Pinned sources

[Tests]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Distribution/Tests.lean
[Product]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Distribution/Product.lean
[Osc]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Osc.lean
[Ridge]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Ridge.lean
[C05]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C05.lean
[C06]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C06.lean
[Sol]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Sol.lean
[SparkLimit]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Spark/Limit.lean
[Cut]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Cut.lean
[Closing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Closing.lean
[Lorentz]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Lorentz.lean
[Boost]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Boost.lean
[Geometry]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Geometry.lean
[Poincare]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Mink/Poincare.lean
[Integrated]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integrated.lean
[Stage]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/BOUNDARY/Stage.lean
[Theatre]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Theatre.lean
[Tar]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Tar.lean

