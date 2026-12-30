# Exact finite original ordered Gaussian coefficients on the owner Target

## Result

These modules extend the locked occupied-bilinear and occupied-reference
packets without editing them. The result establishes the actual
source-algebra/finite-integral bridge, not the historical occupied-ket
theorem itself in Lean4.32.

* ActualBerezinOrientation: physical original slotOrder, reindexed to the
  actual owner's Component type, and one fixed sign of the relative
  permutation. It proves equality of the two entire linear Berezin
  functionals, including every exterior grade, by liftAlternating and
  permutation covariance. The original-oriented top word has integral
  one; the literal owner's top word in that order has integral sign.
  This sign is nonzero, independent of gauge and word. geometryOfStep11
  explicitly derives Even N and N≥2 from the owner's admitted N=M*2*B.
* FlatGaussianOrdered: exact narrow port of the already-proved original
  finite coefficient machinery, including the literal original orderedWord,
  determinant expansion, exclusion of repeated slots, full power expansion
  with correct ordered pairs, and valid/invalid grade branches. The
  Gaussian truncation is the actual finite exterior polynomial. The final
  gaussian_read_full holds for arbitrary matrix and k, including singular
  matrices, excessive grade, wrong parity and generic zero-dimensional
  case. No inverse, positivity, Pfaffian square-root or division by a
  vacuum fiber enters this proof.
* ActualOrderedWordBinding: linear exterior flatten maps precisely across
  the physical original slot order. This sends Paper.gluino, the full
  Berezin functional, Paper.form and Paper.gaussian (finite exponential)
  to the corresponding original flat model. Reuses owner's form_even
  to move even Gaussian past any ordered word. On each actual nonzero
  fine Wilson weight fiber, the previously proved linked kernel equality
  gives actual_raw_word and actual_raw_vacuum with the SAME sign. Neither
  matrix invertibility nor even side is needed for these finite algebra
  identities themselves.
* ActualLinkedIntegral: integrates those identities over exactly the
  actual fine Wilson weight and actual fine gaugeMeasure (N*2).
  No replacement by original one-lattice linkMeasure/gaugeDensity.
  The linked original-coefficient vacuum integral is nonzero via the
  actual owner vacuum theorem. The common sign cancels in normalized
  integral. The exact target basis phase i^k applies to ordered raw words
  of degree k (literal_raw_normalized); this is the separate target-to-
  original λ_t=iλ_o change, not the original Fock i^k from Words(3).
  The exact centered pair reads raw ordered (p,q) plus the reversed
  original charge contact (q,p) times vacuum. Both chiral bilinear labels
  then read the correct contraction of these pairs (the earlier checked
  −6). literal_bilinear_normalized is the literal Paper.expectation on
  the same physical source. owner_linked_bilinear and owner_linked_vacuum
  carry exactly the same κ_N times sign before division.

For unrestricted gauge-dependent row f the Bochner integral identity is
an equality of the totalized integral expressions; no measurability or
integrability of arbitrary unmeasurable input is asserted. Actual
physical continuous/supported observables retain the existing finite-law
integrability where independently established. The proofs use
pointwise source equality on the nonzero fine support and zero weight
elsewhere. No separate vacuum fit or division by pointwise Pfaffian.

## Exact historical coefficient proofs and port provenance

Input repository main 79291abedfb9487f0611b92140a3ba7b2ec7365b.
Owner #1639 6bd1efd2caecae8fc69281ea92b8634e07bde2ed; review #2018
bc16f7abbce8c20756d587156405f5a2a6a8928b. Earlier exact owner/source pins in
../occupied-bilinear/SOURCE_SCOPE.md and ../occupied-reference/SOURCE_SCOPE.md,
SUPPORT_SCOPE.md. Native 4.32 U01 exact definitions are the previously
checked base source copies. No original owner or U01 proof file modified.

Historical modules at main, with exact Git blobs:
- n1/research/mass_gap_u02_sector_source_contact_20261228/
  ActualU2OrderedSourceCongruence.lean:
  11da8c25f0aa0a255d755e79dd30d496110b71e0 (wordSlots and direct
  orderedWord alternating permutation formula)
- n1/research/mass_gap_u02_exterior_source_support_20261228/
  ActualU2ExteriorBerezin.lean:
  17dd54683e8cc10cb2ca2c122f1943d6351b09ef
- n1/research/mass_gap_u02_partial_occupied_Ward_20261228/
  ActualU2ExteriorGaussianExpansion.lean:
  9e95f6a79e193ae6c6f1ea1c8480273d1d3de23d
- same directory ActualU2GaussianProductRead.lean:
  a09c913f794238b21741b42a3b912ea84e8acc4d
- same directory ActualU2GaussianIntegralRead.lean:
  9c96f6d447727be4a98c84734e208cb4694df8fa
- same directory ActualU2GaussianDifferential.lean:
  7a6f1512fa4e111f2a878262a6445477f5e26d94 (gaussianQ exact definition)
- same directory ActualU2GaussianExpWard.lean:
  52b76ca7345da5bd68c664931ad11d50eae08750 (gaussianExp exact definition)
- n1/research/mass_gap_u02_sector_source_contact_20261228/
  ActualU2SourceRank.lean:
  3dc8fc3b197a878e7b395476712d4cd50d7a1d82 (source_word_invalid)

extract-flat.py extracts only the required finite algebra slices from
these pinned public repository files. It writes the pre-4.32-fix
diagnostic source in diagnostics/FlatGaussianOrdered.initial.lean.txt;
it does not overwrite the checked production file. This extraction
includes the direct orderedWord_sum proof (removes unnecessary intermediate
alternating/tensor construction) and replaces the old expansion-agrees
entry point with that direct formula. The exact subsequent Lean4.32 API
and linter fixes are recorded in port-fixes.diff. This is not a wholesale
port of the old 4.19 exterior Ward/occupied chain; those modules are not
imported or counted as proved here.

## Strict replay and unresolved endpoint

Lean4.32.0 commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35,
Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997. replay.sh compiles all
four modules with -j1 --trust=0 -DwarningAsError=true and the checked
previous source lanes. strict-replay.log EXIT=0, 51 audits total
(6+19+11+15), solely propext, Classical.choice, Quot.sound. Source and
receipt hashes locked separately. No source axiom or sorry admitted.

Historical original OccupiedCharacteristic.occupied_raw /
occupied_auxiliary / physical_data already exist in old Lean4.19
(source pins in occupied-reference/SOURCE_SCOPE.md) and cover all
occupied ranks with one common empty-state orientation. The new bridge
removes the actual linked kernel, support, order and vacuum-matching
obstacles to their transport. It does not yet port their occupied CAR,
paired wedges and phase-locked normal form to owner's Lean4.32.
The historical theorem requires Even n independently of support:
geometryOfStep11 supplies it for N=M*2*B; the generic Target existential
N alone does not state evenness. Use the prescribed even selected
trajectory with an explicit proof or condition; don't infer from
IsCutoff. The exact degree-two centered coefficient is now linked to
original raw/contact data, but identifying the whole marked actual
history with the original occupied X/Ψ reading and its quantitative
fixed-period error estimates remains a separate real supplier. No
assertion Step16/17/18 complete or continuum/mass gap proven.
