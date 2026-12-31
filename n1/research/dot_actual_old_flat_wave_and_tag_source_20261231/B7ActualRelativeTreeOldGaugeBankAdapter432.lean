import ActualComparisonCanonicalCAR432
import ActualOwnerOriginalHeldHaar432
import OriginalActualLocalGaugeComparison851
import OriginalActualLocalGaugeRegionPrice851

/-!
The existing compiled original onsite gauge comparison bank is reused
on the literal Author physical retained lattice through the exact
ActualKernelReindex site/slot/group/color adapter. This is the larger
vacuum-projector minor expansion of the same local Gamma_2(r^-1);
the independently reviewed compact normal-order bank is an alternative,
never multiplied simultaneously. Source-only adapter, no target replay.
-/
noncomputable section
namespace Step17Source.Occupied.Marked.RelativeTreeOldBank
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualLocalGaugeComparison851
open XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators

variable {N : ℕ+}

/-- True original group map (same actual fundamental matrix) also
commutes with inverse. Reuse the existing actual group isomorphism. -/
theorem relativeSourceLink_inv (r : Paper.SU2) :
    sourceLink r⁻¹ = (sourceLink r)⁻¹ := by
  change HeldHaar.ownerSourceMulEquiv r⁻¹ =
    (HeldHaar.ownerSourceMulEquiv r)⁻¹
  exact map_inv _ _

/-- Literal original adjoint coordinate matches Author's adjoint
on the INVERSE actual relative frame too. -/
theorem relativeSourceColor_inv (r : Paper.SU2) (a b : Fin 3) :
    (XuGap.ActualFiniteSU2OverlapU01.adjColor (sourceLink r)⁻¹ a b : ℂ) =
      Paper.adjoint r⁻¹ a b := by
  rw [←relativeSourceLink_inv]
  exact color_equal r⁻¹ a b

/-- The Author-side matrix for EVERY key of the existing old bank,
with exactly its chosen minor basis order (not a new sorted order). -/
def authorRelativeOldMinor (r : Paper.SU2) (k : Key) :
    Matrix (Fin k.val.1.card) (Fin k.val.1.card) ℂ :=
  fun i j =>
    let a := modeEnum k.val.1 i
    let b := modeEnum k.val.2.1 (Fin.cast k.property j)
    if a.1 = b.1 then Paper.adjoint r⁻¹ a.2 b.2 else 0

theorem authorRelativeOldMinor_exact (r : Paper.SU2) (k : Key) :
    localMinor (sourceLink r) k = authorRelativeOldMinor r k := by
  ext i j
  by_cases h : (modeEnum k.val.1 i).1 =
      (modeEnum k.val.2.1 (Fin.cast k.property j)).1
  · simp [localMinor, localO, authorRelativeOldMinor, h, relativeSourceColor_inv]
  · simp [localMinor, localO, authorRelativeOldMinor, h]

/-- Exact same old original source slot, translated to the actual
author cut/site map and same physical spin/color, preserving sign. -/
def relativeReindexSigned (cut : Paper.Lattice N)
    (i : SourceSlot N ⊕ SourceSlot N) : SignedSlot (Paper.Component N) :=
  match i with
  | .inl x => .inl (slotEquiv N cut x)
  | .inr x => .inr (slotEquiv N cut x)

def relativeReindexTerm (cut : Paper.Lattice N) (t : Term N.val) :
    PhysicalComparisonTerm (Paper.Component N) :=
  (t.1, t.2.map (relativeReindexSigned cut))

/-- The inverse physical site conversion followed by the existing
slot adapter returns exactly the same Author site and spin/color. -/
theorem relativeOldSlot_sameSite (cut : Paper.Lattice N)
    (x : Paper.Lattice N) (a : Mode) :
    slotEquiv N cut (localSlot ((siteEquiv N cut).symm x) a) =
      (x, a) := by
  change (siteEquiv N cut ((siteEquiv N cut).symm x), a) = (x, a)
  simp

/-- The existing original complete local coefficient at one ACTUAL
physical site and actual relative frame r, with old site recovered via
the very same physical site equivalence. -/
def actualRelativeOldTerm (cut : Paper.Lattice N)
    (x : Paper.Lattice N) (r : Paper.SU2) (k : Key) :
    PhysicalComparisonTerm (Paper.Component N) :=
  relativeReindexTerm cut
    (localTerm ((siteEquiv N cut).symm x) (sourceLink r) k)

def actualRelativeOldBank (cut : Paper.Lattice N)
    (x : Paper.Lattice N) (r : Paper.SU2) :
    List (PhysicalComparisonTerm (Paper.Component N)) :=
  (localTerms ((siteEquiv N cut).symm x) (sourceLink r)).map
    (relativeReindexTerm cut)

theorem actualRelativeOldBank_count (cut : Paper.Lattice N)
    (x : Paper.Lattice N) (r : Paper.SU2) :
    (actualRelativeOldBank cut x r).length ≤ 8^12 := by
  simpa [actualRelativeOldBank] using
    localTerms_count ((siteEquiv N cut).symm x) (sourceLink r)

theorem actualRelativeOldTerm_coeff (cut : Paper.Lattice N)
    (x : Paper.Lattice N) (r : Paper.SU2) (k : Key) :
    ‖(actualRelativeOldTerm cut x r k).1‖ ≤
      (Nat.factorial 12 : ℝ) := by
  exact localTerm_coeff ((siteEquiv N cut).symm x) (sourceLink r) k

theorem actualRelativeOldTerm_length (cut : Paper.Lattice N)
    (x : Paper.Lattice N) (r : Paper.SU2) (k : Key) :
    (actualRelativeOldTerm cut x r k).2.length ≤ 48 := by
  simpa [actualRelativeOldTerm, relativeReindexTerm] using
    localTerm_length ((siteEquiv N cut).symm x) (sourceLink r) k

/-- Exact existing positive all-assignment absolute coefficient total
carried to the literal actual Author sites/relative frames. No change
of weights, no duplicate local projection, no per-state normalization.
-/
theorem actualRelativeOldRegion_coeff (cut : Paper.Lattice N)
    {J : Type} [Fintype J] [DecidableEq J]
    (x : J → Paper.Lattice N) (r : J → Paper.SU2) :
    (∑ k : J → Key, ∏ j : J,
        ‖(actualRelativeOldTerm cut (x j) (r j) (k j)).1‖) ≤
      ((8^12 : ℝ) * (Nat.factorial 12 : ℝ)) ^ Fintype.card J := by
  exact localRegion_absCoefficientBound
    (fun j => (siteEquiv N cut).symm (x j)) (fun j => sourceLink (r j))

theorem actualRelativeOldRegion_length (cut : Paper.Lattice N)
    {J : Type} [Fintype J] [DecidableEq J]
    (x : J → Paper.Lattice N) (r : J → Paper.SU2) (k : J → Key) :
    (∑ j : J, (actualRelativeOldTerm cut (x j) (r j) (k j)).2.length) ≤
      48 * Fintype.card J := by
  simpa [actualRelativeOldTerm, relativeReindexTerm] using
    localRegion_wordLength
      (fun j => (siteEquiv N cut).symm (x j))
      (fun j => sourceLink (r j)) k

/-- The actual corrected local gauge factor uses the very same raw
and repaired tree record maps; the actual designated site list is
unique and supplied by the true owner registration. Insert AFTER
the old local repair comparison operators in expression order
(on their RIGHT in the physical operator word), and exteriorize once.
-/
def actualRelativeOldBankRestoredCAR (cut : Paper.Lattice N)
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N))))
    (Traw Tstar : Paper.Lattice N → Paper.SU2)
    (sites : List (Paper.Lattice N)) (_hSites : sites.Nodup) :
    ActualComparisonClifford (Paper.Component N) :=
  actualWholeComparisonCAR
    (prior ++ sites.map (fun x =>
      actualRelativeOldBank cut x ((Traw x)⁻¹ * Tstar x)))

def actualRelativeOldBankRestoredSymbol (cut : Paper.Lattice N)
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N))))
    (Traw Tstar : Paper.Lattice N → Paper.SU2)
    (sites : List (Paper.Lattice N)) (hSites : sites.Nodup) :
    ActualComparisonExterior (Paper.Component N) :=
  actualComparisonSymbolMap
    (actualRelativeOldBankRestoredCAR cut prior Traw Tstar sites hSites)

end Step17Source.Occupied.Marked.RelativeTreeOldBank
#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.relativeSourceColor_inv
#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.actualRelativeOldBank_count
#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.actualRelativeOldTerm_coeff
#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.actualRelativeOldTerm_length
#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.actualRelativeOldRegion_coeff
#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.actualRelativeOldRegion_length

#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.relativeOldSlot_sameSite

#print axioms Step17Source.Occupied.Marked.RelativeTreeOldBank.authorRelativeOldMinor_exact
