# Step17 common translation covariance — literal finite Target and joint compact receiver

Human operator: Renko6626. Native Astra subagent implementation; no Codex,
GitHub writes, status changes or scoring edits. Adjoint-overlap route; Step17
of the actual owner formalization PR #1639. This packet is intended to supply
part of Step17 and the exact `HierarchyTranslationInvariant` obligation of
our locked Step18–19(a), not replace the earlier source proofs or formalize
all of Step17.

## Source scope

The written proof `overlap_schedule_translations_dec26.md` (Translations)
§1 eqs. (2)–(4) distinguishes microscopic covariance of **nonscalar** terms
from coarse-anchor scalar counterterms. Its §2 eq. (5) averages the connected
scalar exponent, NOT the full expectation; its §3 after eq. (7) uses integer
lattice vectors approaching real displacements on a common enlarged compact
box, with uniform fixed-period C^m bounds; then it passes to the period limit.
Its last part extends to jointly smeared tests using Limits' Fourier extension.
The other mainline research proof `LatticeMove/Move.lean` + `Seam.lean` proves
signed torus covariance for XuGap's `Config/Raw`/U01 source interface. The
`LatticeDag/Split/Fields/Translate.lean` receiver proves mesh→continuum for
factorized lists in that framework. We do not claim those declarations
already concern `Paper.Target` or authorize arbitrary coincident joint tests.
This packet adapts their mathematical method using literal Paper definitions
and the Step16 compact hierarchy; no donor code text is exported.

## Finite Target theorems

1. `FiniteTargetTranslation`: for **all** torus displacement d, the literal
   product-Haar gauge measure and Wilson weight are invariant; `fineSite` and
   `fermionLinks` intertwine the actual doubled fine gauge displacement, and
   forward field strength translates with unchanged orientation. For a unit
   translation, the actual edge seam sign gives the explicit two-slot hopping
   identity (all four axes, any positive N, including wrap).
2. `FiniteSignedBerezin`: the site permutation is replicated 4×3 = 12 times
   and each site sign has twelve copies. Both determinant factors are one.
   `signed_berezin` is for the **actual** `Paper.berezin` top coefficient of
   the exterior algebra: determinant-one covariance on every element, with
   the existing order and Pfaffian normalization. The original bilinear,
   including constant -6, and the odd forward Fλ field transform exactly.
3. `FiniteTargetMajorana`: the literal signed permutation is unitary. Its
   conjugation gives actual hopping, spin matrices, Wilson, hermitianWilson,
   and the CFC sign in actual `Paper.overlap`. Sign is continuous on the finite
   real spectrum even at an isolated zero. This does not assume any overlap
   gap or invertibility. `majorana_slot` proves both explicit AP signs.
4. `FiniteTargetExpectation`: the exact finite Gaussian transforms by signed
   substitution; using the determinant-one Berezin change and actual
   product-Haar permutation, `latticeIntegral_translate` and
   `expectation_translate` prove the respective equalities for every
   Grassmann observable translated by the unit signed action. Both sides have
   the **same** β, c, original lattice sizes and signed denominator. No
   assumption/claim of a nonzero denominator is used for this covariance
   identity (its eventual physical normalization remains a source supplier).
5. `FiniteTargetCorrelation`: same parity-preserving renormalization matrix
   (the actual `Paper.SuperYangMills` condition), complete ordered field list,
   full joint sampled test profile and all repeated points. The final
   `latticeCorrelation_unit_covariant` requires the exact AP signed sample
   relation `g(position(x+unit)) = ∏sign(l_j,x_j) * f(position(x))`. This is
   the honest finite torus covariance and not a claim that arbitrary Euclidean
   compact profiles can cross the seam under ordinary translation without
   that sign. The physical no-wrap support/geometric condition is not proved
   here, nor the corrected finite coincidence prescription. Integer moves can
   be composed using unit moves, but no full multi-step no-wrap theorem is
   stated in this packet.

## Same canonical joint-test compact receiver

`CanonicalTranslationLimit` is the Step17 limit transfer, not an unrelated
existential hierarchy. `TranslationData d16` carries actual compact linear
functionals `cutoff,period`; the limit is **the very same `d16.limit`** from
`Step16CompactData`. It takes spacing positivity and mesh limit, selected
cutoff/volume convergence, the uniform C^r test bound and the **eventual
microscopic invariance of the same corrected source** on each sufficiently
large compact box. These are precise remaining physical suppliers. In the
fixed-period step, the constants r,C are allowed to depend on fixed p, box,
labels, never cutoff j; there is no illicit uniformity over growing p.

Theorems actually show: nearest integer mesh displacement on all four axes;
common enlarged support box for compact joint tests and their moving translates;
convergence in the actual Schwartz topology and derivative budget; invariance
at each sufficiently large fixed-period cutoff limit; then the volume limit;
finally invariance of the actual Step16 extension on **all** Schwartz joint
tests by proved compact exhaustion and continuity. The final type is precisely
`Step18.Canonical.HierarchyTranslationInvariant d16.hierarchy`, ready for the
locked Step18 receiver. No separation or within-half collision restriction.

The finite Target theorems do not discharge `TranslationData.microscopic`
for the corrected canonical source alone: one still needs the physical
nonscalar source/stencil equivariance with the actual seam, the scalar
averaging/contact binding of Translations eqs. (2)–(7), and the uniform local
bounds and common selected cutoff/volume limit of that source. In particular,
strict-time comparisons with literal Target cannot determine a coincident
extension or imply uniform bounds on all varying joint tests.

## Pins, replay and independent scope review

- Main: `79291abedfb9487f0611b92140a3ba7b2ec7365b`.
- Owner PR #1639: `6bd1efd2caecae8fc69281ea92b8634e07bde2ed`.
- Other formal attempt #2018: `bc16f7abbce8c20756d587156405f5a2a6a8928b`.
- Translations source blob `5f988c639db34254db83b538ce41e709b3d2a66e`;
  Limits blob `6cb1cb6755310124994ad9b99596bf95b2c66336`.
- Existing Move blob `842e3917b6a7a5dd89e585fed605e369d987a777`,
  Seam blob `b2f496010dfe5f8462e896bce79b3cd87fcbe9ed`, Translate blob
  `52159e08aba80f5fe2602f8dcb83500c07d23c8e`.
- Actual imported Target blob `3eae9ed00cd7d846fecfd394bc818743f6308a6a`
  (the newer owner Target changed documentation only in this assembly);
  Step02 `05b9b49bd9aad357d41816d2670d6ebcc51a69f3`, Functional
  `94efc3da320d6b8cc7790a6336668904fe9387a5`, Haar
  `c0b9267002c7aca4bc0e401c58b13210d43b2e15`,
  Symmetry `1f877ca29e8b6266f3a345859153cde3827a2c0d`.
- November donor `986dd35e0c0c930b90b0cd5886fb066ff7126be0`.
- Lean 4.32.0, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`;
  reuse the assembled local owner project, three earlier ancestor import-header
  narrowings only, not a claim of a new unmodified owner full build.
- Locked Step18 imported `HierarchyTranslationLaws.lean` SHA256
  `7bacd6f6737f17770797d9e85eb54c1d4b1c6557fdcc7b04e8896b87be1bf890`,
  `Step16CompactBinding.lean`
  `8b5b532acd9ce0b7ab5f3228cf9c405f9a2e58d33da5259806af39c2e46fc93c`,
  `SchwartzTranslationContinuity.lean`
  `6a10eddb1b9df6866e892a8deb844f273c9efe57ed07eb15a072f935d6cfcb8c`.

Replay `bash replay.sh` from this directory after the assembled Step16/Step18
oles are produced. It checks only these new modules and the declaration axiom
audit. Independent reviewer should verify the exact source comparisons, sign
orientation, determinant multiplicity, CFC continuity on finite spectrum,
actual Haar/Berezin change, parity condition and profile seam identity,
mesh cutoff-then-volume quantifier order and same canonical compact receiver.
No mainline completion claim/score or external human review inferred.
