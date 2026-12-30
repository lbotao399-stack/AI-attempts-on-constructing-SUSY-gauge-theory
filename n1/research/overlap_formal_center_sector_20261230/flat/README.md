# Flat adjoint backgrounds and an all-even-side escape from accidental kernels

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· task `overlap-formal-center-sector-20261230` · lane `flat` · route
`adjoint_overlap` · bounded supplier for the existing A09/D11 and finite
functional questions. Human operator Renko6626. OpenAI Codex, GPT-6 family.
The requested variant is GPT-6.3-Astra. The runtime does not independently
attest a finer model identifier. The maintainer retains
[PR 1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
This packet proposes no score, ownership or shared-file change.

## Results and scope

* **Obstruction.** Even on arbitrarily large even sides, all 16 choices
  of central wrap signs leave eight complex massless overlap zero modes at
  a specified commuting toron. [The declaration map](bridge.md) isolates
  the failed donor inference, supplies a sharp two-choice noncentral
  replacement for commuting torons and explains why it does not give the
  donor's measure comparison.
* **Projectively flat fields.** With four antiperiodic (AP) seams, 28
  nonzero even-parity flux classes have gapped flat anchors and seven
  force four complex zeros throughout their flat locus. This classification
  was already obtained in [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907),
  in particular `independent_volume/anchors.md` lines 16–29. We give
  a Lean implementation of the sign classification and kernel embeddings
  and an explicit flat product bound. A single-period gapped field and
  the two-by-two cut are examples from that packet.
* **New finite result.** [The deformation proof](deformation.md) gives a
  same-sector, noncentral, nonflat perturbation in each of the seven
  exceptional classes. For **every even N ≥ 2**, the actual half-overlap
  at the perturbed field has least singular value at least
  $1/(384\cdot2^{40}N)$. Corrected fundamental faces have error $O(N^{-2})$.
  We compute the leading oriented Pfaffian coefficient, identify its
  undivided four-row saturation and give a positive integrated massless
  lower bound at every even side in **all 36 parity-even labels**.
  The smooth anchors of #907 for all 64 labels use a sufficiently-large-side
  argument. Here the seven exceptional anchors require no onset assumption.

All claims concern the original finite SU(2) integration variables, original
compact weight, one full adjoint Majorana field and physical four-AP convention
at theta zero. External fluxes remain external probes. Neither center link
invariance nor the positive neighborhoods identify distinct integrated
sectors. The fixed physical vacuum retains trivial imposed flux.

## Pins and entry points

| Source | Immutable commit | Git tree |
|---|---|---|
| [Main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [Chiral donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |

[Source pins](pins.json) contain Git blob IDs and assembled digests.
All main research paths below are relative to `n1/research/` at main above.
Let **A** mean `overlap_adjoint_20261205/`, **F** mean
`overlap_d11_nonexact_center_flux_20261226/`. The original sources are
A/`overlap_spin_regulator_dec25.md` 19–61,93–113,
A/`measure_and_chiral.md` 27–68,100–149 (use the four-sign update),
A/`gauge_weight.md` 12–103, A/`spectral_mass.md` 19–105,
A/`nonabelian_center_index.md` 5–14,62–72,
A/`four_space_center_surfaces.md`, A/`overlap_spin_limits_dec25.md` §5,
F/`anchors.md` 1–122 and F/`independent_volume/anchors.md` 16–68.
The unchanged D11 criterion and scope at `n1/milestones/catalog.md`
10112–10129,10163–10170 separate the original vacuum from additional
twisted partition questions. Frozen `paper/claims.json` steps 02–04
are relevant interfaces. This supplier does not complete those steps.

## Replay

The directory is self-contained for finite verification. Use the exact
`leanprover/lean4:v4.19.0` release (commit prefix `6caaee842e94`) on PATH,
Python 3.12.14 and SymPy 1.14.0 with mpmath 1.3.0. No external Lean
packages are needed. Run from this directory.

```sh
python3 -I -B replay.py
```

To additionally verify pinned source blobs, use clean detached checkouts
of the three revisions. Assemble the disposable project with the pinned
port script. The last check reads the generated tree without compiling it.

```sh
python3 -I /tmp/flatport/formal/port.py assemble /tmp/flatdon /tmp/flatassembled
python3 -I -B replay.py --sources /path/to/main /tmp/flatport /tmp/flatdon /tmp/flatassembled
```

The optional source check uses Git objects at the pins, so the main checkout
can also be the working branch. The archive includes no donor source.
See [the run receipt](receipt.md), [Lean audit](axioms.txt), [exact
results](exact.json) and [replay log](replay.txt).

## Proof boundaries and next step

* [FlatOperator.lean](FlatOperator.lean) defines the signed shifts on
  site × spin × color, four monomial gamma actions, mass-one Wilson
  polynomial and half-overlap. It proves center invariance in this family,
  cancellation, and embeddings with four and eight spin parameters. The
  spectral sign action follows from a supplied finite diagonalization.
  [FlatClasses.lean](FlatClasses.lean) imports it, checks the classes by
  kernel reduction and passes a four-spin witness from every nontrivial
  cut to that operator.
* The identification with the port's symmetric-square basis, the full
  complex spectral theorem, Fourier completeness, nullity upper bounds,
  deformation estimates, oriented integral and Haar bounds are mathematical
  arguments with [exact checks](check_flat.py). They are outside the Lean
  proof. The donor and port use **Lean 4.32.0**, with Mathlib at
  `81a5d257c8e410db227a6665ed08f64fea08e997`. There is no cross-version
  import or claim of a successful 4.32 port build.
* Odd parity still has zero massless vacuum by the existing A09 input.
  The minimal-pair onset for those 28 labels is untouched. Arbitrary
  nonflat invertibility is false. General source transport, an integrated
  comparison replacing the failed donor step, and a uniform bound or
  Cauchy estimate on unscaled relative physical sector costs remain outside
  this result. The explicit product ball pays a log-volume loss per site.
  No continuum, infinite-volume, supersymmetry or mass-gap conclusion follows.
