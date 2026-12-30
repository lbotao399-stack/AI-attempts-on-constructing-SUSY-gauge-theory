# Actual compact local jet bound → connected source reconstruction

Native Dots Astra contribution, operator Yunbo Sun (Renko6626), supporting the
existing owner PR #1639 formalization (Step17 source chain; existing Issue
#1655 research lane). No new issue claim, GitHub write, score change, Codex
run, or assertion of completion of actual Step17/18/19. Independent review
is still required. The previously locked actual-log, subset, Step18, and
joint-density files are untouched.

## Exact source

Input repository snapshot 79291abedfb9487f0611b92140a3ba7b2ec7365b.
- Translations `n1/research/overlap_adjoint_20261205/overlap_schedule_translations_dec26.md`
  blob `5f988c639db34254db83b538ce41e709b3d2a66e`, §3, especially the
  fixed support enlargement, product C^m norm bound, one-slot telescope,
  common translated compact-cell convergence, equation (7); also §§2,4
  equations (2),(5),(8),(9).
- Limits `n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md`
  blob `6cb1cb6755310124994ad9b99596bf95b2c66336`, §§2,4, (1),(8), the
  same normalized already-subtracted physical coefficient trajectory.
- Reflection blob `beb174559c379ad9e4ffc9b8e89671e49aeee1ba`, actual fixed
  label reflection and anti-linear involution.
- Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, actual
  cached owner project and donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
  Dependency source receipts in DEPENDENCY_SHA256SUMS (local paths relative
  to issue1655-review); earlier dependency packets are separately locked/
  replayed there.

## Result

A real missing estimate in the locked actual-log receiver was a separately
supplied uniform translated coefficient norm and common modulus. The source
only needs local C^m product seminorms on a fixed enlarged compact support.
The receiver formerly quantified all Schwartz words. That difference matters:
we must not promote compact estimates to an unproved global Schwartz bound.

For a fixed list w of actual `Product.Letter` (actual Paper.Field and
one-position joint complex Schwartz profiles), let
`jet m f = max_{0≤j≤m} sup_x ||D^j f(x)||`. This dominates the usual
coordinate jet because directional mixed derivatives along unit directions
are bounded by the same operator norm. The source's order m can therefore
be used with this larger norm; orders and constants are allowed to depend on
the fixed label sequence and enlarged box. No uniform radius in degree is
asserted.

* `CompactJetBounds`: exact unweighted seminorm invariance under true physical
  shifts, and global mean-value estimate
  `jet m (T_v f - T_z f) ≤ jet (m+1) f * ||v-z||`. The extra derivative
  is of the fixed smooth profile, not of the physical source. The enlarged
  support is the original topological support plus the actual closed
  four-dimensional translation cell. A finite union of these sets is
  compact when each profile is compact; the same set contains every
  translated profile and every telescoping difference.
* `ProductTelescope`: a fixed-order, fixed-label, fixed-support
  `FixedWordBound` on **all profiles** in that support, not only the sampled
  orbit, together with separately linear source coefficients, yields
  `|F(T_v w)-F(T_z w)| ≤ |w| C M^|w| δ` where each spectator jet is ≤M≥1
  and each changed slot jet difference is ≤δ≥0. Every actual position is
  replaced once, including repeated or identical labels. The source
  remains ordered; no symmetrization or missing Koszul sign is introduced.
* `SourceLocalModulus`: define `LocalJetFamily` as the above uniform
  eventual physical source estimate for each fixed label list and compact
  support set. Choose M from the finite maximum of original profile jets
  through order m+1. Both the needed common bound B=C M^|w| and a common
  translated Lipschitz bound L=|w| C M^|w| M in physical displacement
  follow. Continuous actual coordinate-to-Euclidean conversion on the
  compact cell gives a modulus in the residue-grid coordinate metric.
  `CompactShiftedZLimit` needs only this local source bound, separate
  profile linearity and pointwise convergence on actual compact words.
  Its equi/bound fields are proved theorems, no longer inputs.
* `ActualSourceLinearity`: actual `wordEval S` is separately complex
  linear by literal canonical slot/tensor linear maps, with exact
  arity and label reindexing. Actual finite old Z=e^{-C}⋆Zns is separately
  linear from the original profile-linear C,Zns by the locked signed
  convolution/exp theorem. These supplier constructors require no new
  family of abstract coefficients or a bound on unsubtracted C.
* `CompactRestriction`: exact algebraic bookkeeping restriction sets
  coefficients to zero outside compact positional words, only to reuse
  the locked all-word receiver. It preserves unit, evenness and the
  actual subset convolution, powers, finite exp/log and translations,
  because every positional split partitions all occurrences, and
  compactness is invariant under each shift. The resulting zero
  extension is **not** a physical Schwartz hierarchy, is not generally
  linear on noncompact tests, and has no physical continuity claim.
  Its noncompact convergence is identically zero inside the formal
  receiver; no noncompact coefficient equality is used physically.
* `CompactConnectedReceiver`: constructs the exact prior
  `AveragedZTwoStage` on these restricted coefficients with the same
  finite cutoffs and periods, C/Zns assignments, actual 4D residue
  average and mesh. Restriction commutes with old/new source, D, the
  connected cell integral and corrected coefficient map. Thus both
  cutoff/volume limits of actual D and actual corrected Zbar on compact
  words are derived with neither C nor PC converging separately.
* `CompactProductPSD`: the actual anti-linear matrix involution and
  monomial row imply nonzero reflection phase, so compact support is
  preserved both ways under literal reflection (including reversal and
  phase). Finite physical D diagonal/reflection laws only on compact
  words suffice for restricted limiting D. Given the original canonical
  PSD and the actual corrected hierarchy's agreement **only on compact
  product coefficients**, derive the exact reflected product Gram
  congruence and positivity on the `CompactHalf` carrier. No corrected
  hierarchy equality outside compact words is used. The existing
  `toHalf`, scalar correction, Gram host and physical labels/reflection
  remain unchanged.

### Exact remaining physical suppliers

These lemmas remove the independent translated-bound/modulus premise from
the compact use of the connected-log chain, not the local physical norm
bound itself. In particular, Limits (1),(8) and the same support margins
and spin lifts must supply `LocalJetFamily` for the original,
already-subtracted normalized measure and the selected cutoff and volume
trajectory. Each compact support set fits in a fixed box with the source
margins; the finite torus/spin-seam identification and uniform physical
RG estimates on that box are not established here. Pointwise convergence
still must refer to the actual common physical source. Primitive finite
profile-linearity or the actual canonical CLM must be bound to that source.
No C/PC bound individually is implied. The old canonical PSD and the
finite scalar D support/reflection laws remain explicit physical inputs.
Construction of the corrected actual joint CLM and its all-joint
continuity/density extension are separate tasks; the compact positivity
theorem assumes that hierarchy realizes the computed compact product
coefficients. No global Schwartz bound inferred from local compact data,
and no Step19 generator positivity or full existence endpoint claimed.

## Replay

`replay.sh` checks exact source/dependency receipts and compiles seven
source modules in a fresh temporary directory against the cached owner /
locked dependency graph. It runs the exact rational mutation script
`check_compact_jet.py`, then checks 52 named axiom outputs for standard
Lean foundations only (propext, Classical.choice, Quot.sound; no sorryAx).
The symbolic check covers 341 mixed/repeated positional words, 5,456
microscopic translated samples and 33,824 exact telescoping tuples.
It kills any-instead-of-all clipping, omitted slot, and omitted spectator
norms/slot count. It also illustrates why the artificial zero restriction
is not globally linear, and why a same-order jet bound cannot replace the
one-extra-derivative translation estimate (actual Gaussian counterexample:
f(x)=exp(-16x²), shift 1/4 at x=0, |1-exp(-1)|>1/2>1/4).
The symbolic tests are finite algebra diagnostics, not numerical evidence
for uniform physical RG estimates.
