# Pointwise exact original U01 kernel on the literal Target regulator

## Proven
ActualKernelReindex.lean is an exact change of coordinate and group
representation on the actual linked coarse field of owner Paper.Target, on
the nonzero support of its actual fine weight (IsCutoff). The source Config
has explicit coordinate rotation x_original + cut + 1, sending the original
last-site all-four-AP link seam to the owner's middle-cut seam in all four
directions. It is not a reselected gauge configuration. The original i-Pauli
adjoint coefficients equal Paper's Pauli adjoint coefficients, by the
owner's reality lemma. The spin, charge, hopping, Wilson and H matrices
then agree under the typed Matrix.reindexAlgEquiv.

The original complex-smul binomial series coefficients agree with the
owner donor series; the finite-dimensional continuous linear equivalence
commutes with the literal tsum. Equality with cfc Real.sign is used only
on the owner's proved Safe band from Regular (and therefore avoids the
zero-eigenvalue ambiguity). The original occupied projection equals
the donor projector on the same actual linked field. The original D can
be singular; no D inverse is invoked. The physical original charge kernel
reindexes to the earlier compiled Step17Source.Bilinear.originalKernel
for every admissible actual fine-supported gauge field, with regularity
obtained from Paper.wilsonFamily.

Strict replay: Lean4.32.0 commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35,
Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997. 21 new standard-only axiom
audits and 18 exact imported base-port audits; total 39, EXIT=0.
The pinned base source copies are taken unmodified from current main's
native4.32 archive, not hand-ported by this lane. The two port diffs are
recorded, and the original U01 kernel definitions are byte-identical.
Replay requires already checked occupied-bilinear and bilinear modules,
and their narrow exact owner dependency closure; no blanket Mathlib build.

## Source pins
Repository main 79291abedfb9487f0611b92140a3ba7b2ec7365b.
Owner PR #1639 6bd1efd2caecae8fc69281ea92b8634e07bde2ed: exact Paper.Step02,
Paper.Wilson, Paper.Target, YM.CF.Operator.Series; earlier checked
owner dependency closure and phase map. Review PR #2018
bc16f7abbce8c20756d587156405f5a2a6a8928b.
Source original U01 definitions at main:
- n1/research/mass_gap_u01_finite_input_20261228/ActualSU2HaarU01.lean blob
  0c82236f8882a90f1f14326ab4ca026fc9b0116d.
- same directory ActualFiniteSU2OverlapU01.lean blob
  9287938d111acdb9cd5f71a1e66870e27af6f243.
- Native 4.32 source-only archive
  n1/research/u04_original_full_incident_native432_20261230/XuGap/
  ActualSU2HaarU01.lean blob 7f48375d8e14cfa82d8d0c33c8e61921c2bee424,
  ActualFiniteSU2OverlapU01.lean blob 387f776c46101b6a23d1dc074ed084261e0468b5.
  Exact diffs against older definitions use already accepted import and proof
  syntax changes only. All physically relevant definitions unchanged.

## Existing original occupied theorem and remaining precise interface
The project already proved raw/centered occupied identity on original U01:
- n1/research/mass_gap_u02_occupied_20261228/OccupiedCharacteristic.lean,
  blob 3a60bbf89c1655d4ec05e6ec6825342da5b8c2ab:
  physical_data, occupied_raw, occupied_auxiliary use one common EmptyState
  and independently paired wedges, same field order and i^k, arbitrary rank.
- OccupiedProjector.lean 13ed59992e6fddabd05972bdc6744ca69b6ee8c6,
  OccupiedLaws.lean 49c6fa70505ccf7f9f0919d8b5494260ab068527:
  original pointwise and finite integrated source law.
- n1/research/mass_gap_u02_native_occupied_identity_20261228/
  ActualU2NativeRawOccupiedIdentity.lean blob 757d2514fe0cfdd3110050ab37d38274343df328:
  direct paired wedge=Gaussian functional via Ward and top normalization.
- overlap_occupied_words_erratum_dec28.md 53e2e6e1f8998d8885494506148a3c045ac32ca4:
  X annihilates Ω+, not X†. Actual centered X order unchanged.

These historical occupied modules compile in Lean4.19.0; original full
receipt verifies 250 modules and 1441 reports. They have not been ported
or replayed in owner's 4.32 project here. The exact finite kernel identity
does not assert that the old coarse gauge density equals the owner's fine
density or measure. One must prove nonzero original coarse collar on the
actual reindexed links, or adapt occupied algebra to the gap proof alone;
there is no need to identify the two measures for the pointwise theorem.

A separate slot-order/Berezin comparison remains: let e be original
slotOrder^-1 followed by slotEquiv on the actual target. Its orientation
relative to Paper's Fintype.equivFin order is a fixed nonzero sign. For the
ordered basis product the two Berezin conventions differ by that sign;
one must expand gaussianOn or use the existing exterior coefficient map
to prove exactly the same sign for every raw ordered word, including
degree-two/contact pair. This is before dividing by either integrated
vacuum; no phase may depend on gauge or insertion. Then exact original
occupied source identity can be transported pointwise and integrated
against the owner's actual fine measure, retaining its weight and
auxiliary vacuum κ. No claim of the full same-history physical marked
trajectory comparison, uniform relative bound, or Step16/17/18 closure.
