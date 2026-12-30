# Literal Step17 no-wrap geometry and nearest mesh covariance

Operator Renko6626; implementation by native Astra subagent, no Codex, no
GitHub write, no score change. Adjoint-overlap route, Step17 of owner formal
chain #1639, building on the locked six-module translation packet.

## Actual proved result

`SampleGeometry.lean` uses `Paper.position`, the exact centered
`ZMod.valMinAbs` representative in the half-open integer interval
`(-N/2,N/2]`, and the original all-axis `targetCut = floor(N/2)` from the
literal `Paper.latticeIntegral`. The cut is therefore *after* that maximal
representative, including the positive half-period point for even N.
`NoWrapSamples x d` says that every translated lifted integer of every
insertion is still in that exact half-open interval. `sample_shift` proves
real sample equality under that condition. Both forward and inverse interior
conditions force the same no-wrap condition, using `ZMod.valMinAbs_spec`.

The two profiles are `f` and the actual `translateTest (meshVector a d) f`,
both supported in the **strict** centered physical box. If a tuple wraps,
nonvanishing of either the original sample or the translated sample implies
no wrap by the forward/inverse lift theorem; hence BOTH sampled values vanish.
If a tuple does not wrap, for a unit displacement the actual product of AP
word signs is 1: no inserted row begins at the actual cut. The exact
`actual_unit_sample_read` therefore discharges the earlier `hread` of
`FiniteTargetCorrelation.latticeCorrelation_unit_covariant`, yielding
`latticeCorrelation_unit_noWrap`. No contact or distinct-coordinate
restriction occurs inside the joint profile, and no assumption on denominator
nonvanishing is needed for the equality itself (physical normalization still
requires it).

`IntegerMeshCovariance.lean` establishes **all** signed integer displacements
on all four axes, `latticeCorrelation_mesh_noWrap`. Intermediate translated
supports remain in the same strict box by componentwise interpolation of the
actual endpoint tests. A well-founded induction on the sum of the four
integer absolute values takes one signed unit step toward zero; a negative
step uses the proved forward unit equality in reverse. This preserves the
actual same lattice, Z, β, c, normalization and ordered word. The extra lemma
`sample_read_of_noWrap_sign` applies to arbitrary integer d and any phase
which is one on nonwrapped samples (wrapped samples are zero). The theorem
for arbitrary integer displacements does **not** claim a general wrapped
operator phase formula outside this domain; such a formula is unnecessary
for these zero-extended compact tests.

`NearestMeshBinding.lean` proves coordinatewise floor error < a for the exact
`meshVector` and `meshIndex` already used by `CanonicalTranslationLimit`.
The endpoint bound lemma follows from compact support. If the endpoint
coordinate magnitudes are bounded by B, the physical centered box has margin
δ with `2(B+δ)<aN`, and `0<a<δ`, the nearest lattice translated profile and
original profile fit. `eventually_nearest_mesh_covariance` gives the actual
bare finite equality eventually along the selected cutoff with margin; it can
be used at fixed sufficiently large physical period. The further corollary
`eventually_nearest_mesh_growing_period` derives this directly for any fixed
compact f and fixed real v in the target regime `a→0, aN→∞`, without an
independently supplied support margin. No inappropriate diagonal replacement
of the canonical fixed-period-then-volume limits is asserted.

## Scope and remaining work

Literal `Paper.latticeCorrelation` is NOT the entire corrected compact
contact hierarchy of the written construction. The finite theorem here
covers its original ordered field product, with actual parity-preserving Z,
and ordinary Euclidean profile translation only on the specified support
domain. The original finite signed expectation theorem covers arbitrary
Grassmann observables translated by the unit torus move, whereas this packet
uses the narrower support geometry to remove the literal sampled-test
premise. The canonical corrected source still needs the explicit nonscalar
stencil covariance and common connected-scalar exponent averaging/contact
comparison (Translations eqs. (2)–(7)), common selected limit and uniform local
bounds. The `TranslationData.microscopic` supplier for that corrected source
is not inferred solely from the literal Target finite theorem. No Step17
completion or mainline score claimed.

## Pins and replay

- Main `79291abedfb9487f0611b92140a3ba7b2ec7365b`, owner PR #1639
  `6bd1efd2caecae8fc69281ea92b8634e07bde2ed`, #2018
  `bc16f7abbce8c20756d587156405f5a2a6a8928b`.
- Actual imported `Paper/Target.lean` blob `3eae9ed00cd7d846fecfd394bc818743f6308a6a`;
  owner pinned blob `967fa99dc901bf0d66349b641fde1156cf62364c` changes only
  the `latticeField` docstring, mathematical definitions identical.
- Written Translations blob `5f988c639db34254db83b538ce41e709b3d2a66e`, §§1–3;
  Limits blob `6cb1cb6755310124994ad9b99596bf95b2c66336`.
- Locked `translation/FiniteTargetCorrelation.lean` SHA256
  `3ecec02cd0f292c692deb7035c748f1dcc37a7a1fbd1f4c09364727da58e85ac`,
  `translation/CanonicalTranslationLimit.lean`
  `8a03900be8ef5ad858b136e7ae08e1ae6eb9a9b76ec7d4ee4a854d31dba282c7`.
- Lean 4.32.0, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`,
  `Mathlib/Data/ZMod/ValMinAbs.lean` actual `valMinAbs_spec` and
  `valMinAbs_mem_Ioc`. Same cached owner assembly and prior import-header
  narrowings as the locked Step16/18/translation packages; no claim of a
  new unmodified full owner build.

`bash replay.sh` compiles three new source modules and audits every public
new declaration, against the locked translation and Step18 compiled modules.
`check_geometry.py` is a separate exact integer regression of both centered
endpoints, seam position, arbitrary winding sign and both-zero wrap sample
property (N=1..40, |d|≤3N), not a proof of the universal theorem. Independent
review should check the two directional interior arguments, exact valMinAbs
endpoint convention, AP sign and negative shift composition, support
convexity across intermediate path, and eventual nearest mesh margin. No
source donor text is copied.
