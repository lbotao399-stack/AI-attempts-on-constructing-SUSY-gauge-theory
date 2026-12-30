# Scope and replay receipt

Task `overlap-formal-center-sector-20261230` on
[1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
route `adjoint_overlap`, D11/A09, finite functional step 03.
The bounded target is the AC bound on the first difference
in CE/defects (C9). [README](README.md) records the remaining gap.
This is a standalone local supplier to the article and port.
The project acceptance still requires the original regulator
law and preservation of the target data through the limits.

Human operator Renko6626, OpenAI Codex GPT-6 family with three
inherited-model AI workers, 30 December 2026 UTC. The requested
GPT-6.3-Astra label and effort were not independently visible.
Local branch `work/1655-overlap-formal-center-sector-conditioned-first-defect`
starts at the exact main pin `2132234d97c878a75827fbc268fe8642d228f42d`
with tree `967f700802ecee881992ac170871f40dbf43e6eb`.
All changes lie in `n1/research/overlap_formal_center_sector_20261230/conditioned_first_defect`.
The archive's revision.json identifies the result commit, full tree,
lane tree, every changed blob and the incremental Git bundle.
The live #1655, #907 and #1639 scopes were reread. The main
instructions, November priority, milestone catalog, obstruction
register and original route are retained. Previous results and
shared sources, index, issue, port, owners and scores remain unchanged.

## Immutable source inputs

See [pins.json](pins.json) for commits, trees, individual blobs,
previous ZIP and bundle checksums and toolchain pins.
The full replay checks 162 main blobs, all 47 historical #907
input blobs, the #914 and #936 anchors, the frozen port and donor,
and all four listed input archives against their Git revisions.

| Alias or input | Commit | Role |
|---|---|---|
| F original #907 | `2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250` | source manifest |
| #914 primary | `67aea1b299a523e7915c2d114ba5f2188f0dc623` | five unchanged blobs |
| #914 ready | `3bf0f32190306a4e27fc1fea2c0d90853a5b9426` | eight unchanged blobs |
| #936 merge | `c26ffd1ab7b04d2df1a0c359c62a289902d50b93` | nine unchanged blobs |
| pfaffian | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | orientation and port bridge |
| low_list | `74586ba7cadf0ff1af43efab241b58d87b858a72` | words (R8) scope |
| positive_words | `8c24cb1ead6a933d3448a19077527f4b9e2f6d6b` | scope only |
| low_rank_pressure | `757712ea760e6d794c32193f434b6d025916c9f9` | pressure (P1), archive |
| Q first_quartet_integral | `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf` | block (B1), local (L4), archive |
| PI protected_index_weight | `2e90ae4cc365489f5bd511cdacfdc84745e7ccce` | odds, geometry, determinant, archive |
| CE conditional_excess_counts | `93a114007a00833e22d218fd022e851dee9551d4` | pencil, defects, history, obstruction, archive |
| Frozen #1639 | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | article and overlay |
| November chiral | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | full overlap, spin, Fock, representation |

CE tree `5cb1061febf6e37cd51e09a89fc53529b456b34f`,
lane `59d9d51d1e54a2a632f2022bf95d63e8a465f093`.
Its input ZIP SHA-256 is
`d2116099eaf29a61b61958c8204934d7dd091189d831be876a6d464e27ffb2bd`.

## Physical and mathematical interface

A and F are the directories
`n1/research/overlap_adjoint_20261205` and
`n1/research/overlap_d11_nonexact_center_flux_20261226` at
[the main pin](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research).
Use A/gauge_weight §1, A/overlap_spin_regulator_dec25 §§1–2,
F/anchors 4–52, A/measure_and_chiral §§1–3 and
A/spectral_mass §§1–3. Use the complete signed sources of
F/sources, including the shift of seams and representatives
at 74–85. The scalar here belongs to PI/odds for Q/block
(B12) with the original index selector
$\Phi=(\nu^2-4h^2)/(4(r^2-h^2))$ and
$J_r=[u^r]\operatorname{Pf}(C(D+uI))$.
On the protected stratum this is the product after the forced
$r$ zeros at minimal kernel and vanishes at extra zeros.
The clipped law still retains all these configurations.
This keeps the original ordinary rows on the left at $\sqrt a$,
equation rows first at $a^{-1/2}$ and their prescribed contact
subtraction. No inverse propagator moment or physical-row
majorization by a scalar is used as an assumption.

For the port apply pfaffian/bridge §§1–2 in the assembled
`YM/CF` tree. Use the frozen `Matter/Rep.lean` overlay through
its donor inserts 81–97 for `SU.matter`, and
`Matter/Pair.lean` 17–20 for `SU.Pair.pairing`. Change real
adjoint coordinates unitarily, rows contragrediently and skew
forms by congruence. Use `Lattice/Frame.lean` 24, 63–121
(`Lat.Tx`, `Lat.frame`, forward-shift switches), with the
four actual spin signs on the shifts. The gap uses
`Operator/Gap.lean` 45–48, 199–212 (`WilsonFrame.H0`, `H`,
`gap`) and corrected commutators at most $1/60$.
Use `Lattice/Cliff.lean` 34, 56–67 for `spinJ` and its
intertwining and `Lattice/Overlap.lean` 52–58 for the literal
`WilsonFrame.overlap` and `overlap_action`. In the real color
basis spinJ times complex conjugation commutes with the signed
hops and full overlap. Restrict its input to the opposite chirality
and pass the full output and link derivatives to (R1). Use
`Fock/Laplace.lean` 34–35 and `Fock/Pairs.lean` 55 for
`pf`, `pf_spread` and `paired_vac` with the original orientation.
These are mathematical interfaces. The local Lean proof modules
use Std independently of any assembled port. No donor content
is redistributed. The frozen Mathlib pin is
`81a5d257c8e410db227a6665ed08f64fea08e997`.

## Dependencies and limits

* (R1)–(R7), (M1)–(M6) use the Wilson gap, A/marked_locality
  16–90, Q/local (L4), PI/determinant (D3) and the finite product
  identity. The area step uses the polynomial Markov inequality,
  area formula and the ordinary isolated-root bound of Bézout.
  Centering the chosen border removes the second-derivative
  cancellation shown in check_response.py. Only the selected
  part has been bounded. Neither a full-response hypothesis nor
  a negligible total probability of failed geometric tests
  is taken for granted.
* (W1)–(W5) use CE/pencil, in turn A/uv20_exact_blocking
  27–64 and Q/block, and the true normal overlap. (W6)–(W7)
  add CE (C4) at enlarged heights, hence the pressure and tube
  estimates of low_rank_pressure and PI/diffuse with their
  original smooth, frame, depth and trajectory inputs. Neither
  dropping the hard determinant from bin masses nor changing
  to a newly calibrated coarse action is justified.
* (H1)–(H7), (U1)–(U3) and (T1)–(T6) use the zero-mass second
  moment in CE/history (H3), hence F/pressure (3), (5), §1
  item 1 and PI/diffuse (F1), including the protected endpoint
  lower estimate. In particular the selected residual must retain
  the specified tube. The raw designs are independent of the
  field, using the same rank observable, label population and
  resolution for every interpolation length. The independent
  pair law uses two separate draws from the actual tilted
  ensembles. It implies no independence of the gauge variables
  within either draw. The shuffled probes of (H2) alone leave
  the between-event difference untouched. In (U3) the sign
  of the covariance matters. (T2) cancels it by using different
  raw observation lengths, with (T4) still open.
* (L1)–(L4) additionally use A/magnetic_flux_multiplicity_review
  5–48, its fixed-smooth two-dimensional index input,
  A/smooth_index_bridge, A/nonabelian_center_index §§2–4,
  A/thermal_charge_one 5–13, A/plaquette_low_mode_count (2)–(3),
  F/anchors 123–153 and 181–216, PI/geometry and PI/islands.
  The upper probability bound uses the lower normalization in
  CE/obstruction (X3). No uniform continuum theorem on growing
  degree is imported. Both rare selections are taken inside the
  same flux class. Matching selected patch laws, even with exact
  agreement of the first endpoint moment, cannot establish the
  general second-coefficient comparison.
* The [#1628 clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690)
  involves a positive sea and mass-dependent subtraction.
  It supplies none of these exact-zero comparisons. No result
  here determines sector odds, establishes C7/C9 or proves the
  positive-word physical estimate.

## Replay and scope of verification

Use `python3 -I -B -W error replay.py` in this directory with
either Lean binary on PATH for the self-contained checks.
Full pin verification additionally uses local Git inputs and
the four exact ZIPs. The actual invocation was

```sh
set -e
for x in 19 32; do
PATH=/tmp/pf-build/lean-4.$x.0-linux/bin:$PATH python3 -I -B -W error replay.py \
  --repository /workspace/cf-1655 \
  --first /workspace/pf-1655 \
  --second /workspace/low-1655 \
  --pressure /workspace/cf-1655 \
  --pressure-zip /tmp/fq-input/packet.zip \
  --port /workspace/cf-1655 \
  --donor /tmp/pf-up \
  --words /workspace/pw-1655 \
  --quartet /workspace/cf-1655 \
  --quartet-zip /workspace/scratch/fq-deliver/issue-1655-first-quartet-integral-exact.zip \
  --protected /workspace/cf-1655 \
  --protected-zip /workspace/scratch/pi-deliver/issue-1655-protected-index-weight-exact.zip \
  --counts /workspace/ce-1655 \
  --counts-zip /workspace/scratch/ce-deliver/issue-1655-conditional-excess-counts-exact.zip > replay4$x.log || { tail -30 replay4$x.log; exit 1; }
tail -22 replay4$x.log
done
```

* [4.19](replay419.log) and [4.32](replay432.log) passed.
  The driver invokes `lean -o` for each of the four modules
  in a fresh directory, then `lean Audit.lean`. The 44
  named public declarations give byte-identical
  [axiom reports](axioms.txt). Only propext, Quot.sound and
  Classical.choice or subsets occur. No proof holes or added
  axioms. No formalization claim for the analytic estimates.
* [Border](Border.lean) proves the leading-jet rule for
  signed lists of product terms over general scalars, by an
  arbitrary-order convolution proof. For (R5) take the
  Leibniz words, recording delay one for each centered row
  and zero for hard rows. The constant entries in the
  centered rows vanish. A term sending a hard row to a
  soft column vanishes at the leading degree by wrongColumn.
  The remaining terms give the two determinants by block
  permutation signs on paper. Use one added row for (R6).
* [Moments](Moments.lean) proves the weighted second-moment
  charge of (M1), the full mixed term and the finite signed
  support-correction bound in (U3). Here mean denotes an
  unnormalized sum, and twice is scaled by the square of
  total mass. Use common integer units after clearing
  rational weights and score denominators.
* [Interpolation](Interpolation.lean) recovers the value
  at zero of a polynomial from its values on any list of
  distinct integer nodes longer than the degree. Repeated
  divided differences are exact for integer coefficients.
  Apply after denominator clearing to the polynomial parts of
  (T2) in rational fixtures. The large-node stability,
  analytic tails and real extension are paper arguments.
* [Cuts](Cuts.lean) proves cancellation of parity contrasts for
  lists of integer patch functions omitting a cut along each
  path. It gives the two-cut error bound at some corner.
  The magnetic fields, their indices, disintegration and
  probability estimates are paper arguments.

The exact Python checks ran on Python 3.12.14 and SymPy 1.14.0.

| Script | Finite evidence |
|---|---|
| check_response.py | 18 even and 180 odd bordered-minor identities, a failure without centering, six rectangular Jacobians, 120 radial integrations and both exponents |
| check_coarse.py | 160 Schur responses including ties, 15 variance decompositions, 64 total variation inequalities, 12 exterior covariance identities |
| check_probes.py and check_raw.py | exact binary transforms, level bounds, 128 conditional sweeps and 30 raw projection and covariance cases including unmatched readings |
| check_matching.py | 5,310 binomial pairs, 68 two-law matched values, 1,947 density cases |
| check_local.py | 3,756,480 magnetic faces, 211 masks, 1,441 tree atoms, 32 variance selections, 1,012 parity marginals and ten momentum counts |

These are exact algebra and regulator diagnostics. The fixtures
do not estimate an interacting gauge integral.

## Adversarial review

The coarse worker derived (W1)–(W7), the improvement (M6) and
their checks. The probes worker derived (H1)–(H7), (U1)–(U3)
and their checks and suggested the product-law strengthening
(T6). The local worker derived (L1)–(L4), the many-cut and
remaining-score variants, their checks and Cuts.lean. I derived
the response and moment estimates through (M5), interpolation
(T1)–(T5), the matching and response checks and the other three
Lean modules. I integrated the proofs and reviewed these inputs.

The coarse and probes workers challenged (R2), including
the rank-four normalization, charts, polynomial area and
exceptional pairs. Both checked (M1)–(M5). The local worker
reviewed (W1)–(W7), (M6), the raw covariance and the probes.
The probes and coarse workers independently examined the
magnetic construction. The local and probes workers reviewed
(T1)–(T5) independently, including the factorial weights and
the two-copy calculation. I made explicit the common rank
maps across lengths, Kramers convention, measurable selections
and independent designs. The additional (T6) proof uses the
second-moment enumeration suggested during that review.
This is same-family AI review. No outside referee, award or
scientific acceptance is implied.
