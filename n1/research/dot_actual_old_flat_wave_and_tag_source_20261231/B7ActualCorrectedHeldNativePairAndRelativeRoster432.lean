import ActualOccupiedHeldPhysicalRepairPair432
import OriginalActualCommonTreeGauge851
import B7ActualRelativeTreeWitnessSupport432
import B7ActualRelativeTreeOldGaugeBankAdapter432

/-!
Literal corrected actual held native pair and relative gauge role.
Reuse the already existing real selected repair constructor, SAME
auxiliary forest and compiled OriginalActualCommonTreeGauge851 cap.
The finite original local gauge bank is now fed by that exact relative
tree and its true potential changed-link support. No new raw S or law.
Source-only bindings, no all-role integration or target replay.
-/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedPair
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.RelativeTreeOldBank
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCurvatureChord851
  XuGap.ActualCommonTreeGauge851
  XuGap.B7ActualRelativeTreeWitnessSupport432
  XuGap.ActualLocalGaugeComparison851
open XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- No choice of a new forest: the old actual held path record. -/
def actualAuxiliaryCommonForest (F : ActualAuxiliaryForestPaths n) :
    CommonForest n where
  root := F.root
  route := F.route
  endpoint := F.endpoint
  rootPath := F.rootPath

theorem actualAuxiliaryCommonForest_undo
    (U : Config n) (F : ActualAuxiliaryForestPaths n) (x : Site n) :
    undoTree U (actualAuxiliaryCommonForest F) x =
      actualAuxiliaryUndoFrame U F x := rfl

structure ActualCorrectedHeldNativePair (n m : ℕ) [NeZero n] [NeZero m] where
  original : ActualHeldNativePair n m
  W : Config n
  relative : Site n → SU2

/-- Construct the genuine old selected repaired fields once; the raw
physical Vcolumn remains unchanged. Only the compatible reference is
reframed in the SAME raw auxiliary tree. -/
def actualCorrectedHeldNativeRepairPair
    {FineCell CoarseCell : Type}
    (L : ℕ) (V : Config n) (U : Config m)
    (gf : Site n → SU2) (gc : Site m → SU2)
    (CF : CellComplex (n:=n) (Cell:=FineCell))
    (CC : CellComplex (n:=m) (Cell:=CoarseCell))
    (fitF : FineCell → Site n → SU2)
    (fitC : CoarseCell → Site m → SU2)
    (aF aC d0 : ℝ) (χ : ℝ → ℝ)
    (forest : ActualAuxiliaryForestPaths n) :
    ActualCorrectedHeldNativePair n m :=
  let old := actualHeldNativeRepairPair L V U gf gc CF CC fitF fitC
    aF aC d0 χ forest
  let F := actualAuxiliaryCommonForest forest
  ⟨old,
    commonFine L old.Ustar V old.Vstar F d0 χ,
    relTree V old.Vstar F⟩

/-- The correction for the actual selected original repaired field.
No change to its physical Vcolumn. These two identities explicitly
tie the cap theorem to the literal native original pair. -/
theorem actualCorrectedOriginalPair_identity
    {FineCell CoarseCell : Type}
    (L : ℕ) (V : Config n) (U : Config m)
    (gf : Site n → SU2) (gc : Site m → SU2)
    (CF : CellComplex (n:=n) (Cell:=FineCell))
    (CC : CellComplex (n:=m) (Cell:=CoarseCell))
    (fitF : FineCell → Site n → SU2)
    (fitC : CoarseCell → Site m → SU2)
    (aF aC d0 : ℝ) (χ : ℝ → ℝ)
    (forest : ActualAuxiliaryForestPaths n) :
    let P := actualCorrectedHeldNativeRepairPair L V U gf gc CF CC
      fitF fitC aF aC d0 χ forest
    P.W = gaugeFrame P.relative P.original.Vf ∧
      P.original.Vcolumn =
        rawColumn L P.original.Ustar V (actualAuxiliaryCommonForest forest) d0 χ := by
  constructor <;> rfl

/-- Actual common physical link cap at the corrected two-clip
reference. This is the EXISTING original native CommonTree theorem
applied to the genuine held repair pair, not a new cap hypothesis.
-/
theorem actualCorrectedHeldPairLinkCap
    {FineCell CoarseCell : Type}
    (L : ℕ) (V : Config n) (U : Config m)
    (gf : Site n → SU2) (gc : Site m → SU2)
    (CF : CellComplex (n:=n) (Cell:=FineCell))
    (CC : CellComplex (n:=m) (Cell:=CoarseCell))
    (fitF : FineCell → Site n → SU2)
    (fitC : CoarseCell → Site m → SU2)
    (aF aC d0 : ℝ) (hd : 0 ≤ d0)
    (χ : ℝ → ℝ) (hχ : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (forest : ActualAuxiliaryForestPaths n) (l : Link n) :
    let P := actualCorrectedHeldNativeRepairPair L V U gf gc CF CC
      fitF fitC aF aC d0 χ forest
    XuGap.ActualNativeQuaternionChord851.chord
      (P.W l * (P.original.Vcolumn l)⁻¹) ≤ 4*d0 := by
  let old := actualHeldNativeRepairPair L V U gf gc CF CC
    fitF fitC aF aC d0 χ forest
  exact actualCommonTreeLinkCap L old.Ustar V old.Vstar
    (actualAuxiliaryCommonForest forest) d0 hd χ hχ l

/-- Original true signed lifted path cap, applied to the same actual
corrected held pair. No independent path or gauge field. -/
theorem actualCorrectedHeldPairPathCap
    {FineCell CoarseCell : Type}
    (L : ℕ) (V : Config n) (U : Config m)
    (gf : Site n → SU2) (gc : Site m → SU2)
    (CF : CellComplex (n:=n) (Cell:=FineCell))
    (CC : CellComplex (n:=m) (Cell:=CoarseCell))
    (fitF : FineCell → Site n → SU2)
    (fitC : CoarseCell → Site m → SU2)
    (aF aC d0 : ℝ) (hd : 0 ≤ d0)
    (χ : ℝ → ℝ) (hχ : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (forest : ActualAuxiliaryForestPaths n) (x : Site n) (p : List Step) :
    let P := actualCorrectedHeldNativeRepairPair L V U gf gc CF CC
      fitF fitC aF aC d0 χ forest
    XuGap.ActualNativeQuaternionChord851.chord
      (signedTransport P.W x p *
        (signedTransport P.original.Vcolumn x p)⁻¹) ≤
      (p.length : ℝ) * (4*d0) := by
  let old := actualHeldNativeRepairPair L V U gf gc CF CC
    fitF fitC aF aC d0 χ forest
  exact actualCommonTreePathCap L old.Ustar V old.Vstar
    (actualAuxiliaryCommonForest forest) d0 hd χ hχ x p

/-- Same actual original relative frame at a true coarse root. -/
theorem actualCorrectedHeldPairRoot
    {FineCell CoarseCell : Type}
    (L : ℕ) (V : Config n) (U : Config m)
    (gf : Site n → SU2) (gc : Site m → SU2)
    (CF : CellComplex (n:=n) (Cell:=FineCell))
    (CC : CellComplex (n:=m) (Cell:=CoarseCell))
    (fitF : FineCell → Site n → SU2)
    (fitC : CoarseCell → Site m → SU2)
    (aF aC d0 : ℝ) (χ : ℝ → ℝ)
    (forest : ActualAuxiliaryForestPaths n) (x : Site n)
    (hx : forest.root x = x) :
    (actualCorrectedHeldNativeRepairPair L V U gf gc CF CC fitF fitC
      aF aC d0 χ forest).relative x = 1 := by
  let old := actualHeldNativeRepairPair L V U gf gc CF CC
    fitF fitC aF aC d0 χ forest
  exact relTree_root V old.Vstar (actualAuxiliaryCommonForest forest) x hx

section AuthorBank
variable {N : ℕ+} [NeZero N.val]

/-- Actual potential sites from original selected changed-link roster
on the SAME true auxiliary forest (not from the base-point r value).
-/
def actualRelativeSelectedSites
    (forest : ActualAuxiliaryForestPaths N.val)
    (S : Finset (Link N.val)) : Finset (Site N.val) :=
  relativePotentialSites (actualAuxiliaryCommonForest forest) S

theorem actualRelativeSelectedSites_card
    (forest : ActualAuxiliaryForestPaths N.val)
    (S : Finset (Link N.val)) (B : ℕ)
    (hB : ∀ e ∈ S,
      (relativeReadFiber (actualAuxiliaryCommonForest forest) e).card ≤ B) :
    (actualRelativeSelectedSites forest S).card ≤ S.card * B :=
  relativePotentialSites_card (actualAuxiliaryCommonForest forest) S B hB

/-- Every actually nonidentity relative frame is covered by the
same selected possible tree-read site set when its true raw/repaired
changed links are included in S. Keep the whole potential set even
where r happens to equal one at a base evaluation. -/
theorem actualRelativeSelectedSites_covers
    (V Vs : Config N.val) (forest : ActualAuxiliaryForestPaths N.val)
    (S : Finset (Link N.val)) (hS : ∀ e, V e ≠ Vs e → e ∈ S)
    (x : Site N.val)
    (hx : relTree V Vs (actualAuxiliaryCommonForest forest) x ≠ 1) :
    x ∈ actualRelativeSelectedSites forest S :=
  relTree_ne_one_mem_potential V Vs (actualAuxiliaryCommonForest forest)
    S hS x hx

/-- The literal old compiled local price roster, on the actual source
site and SAME relative tree group. The existing exact Author signed
slot adapter preserves site, spin/color and inverse adjoint. -/
def actualRelativeBankFromHeldForest
    (cut : Paper.Lattice N) (V Vs : Config N.val)
    (forest : ActualAuxiliaryForestPaths N.val) (x : Site N.val) :
    List (PhysicalComparisonTerm (Paper.Component N)) :=
  (localTerms x (relTree V Vs (actualAuxiliaryCommonForest forest) x)).map
    (relativeReindexTerm cut)

/-- Genuine corrected relative-frame finite PRE-pairing coefficient
price: one old native full minor/vacuum-word key per ACTUAL potential
relative site determined by the same changed-link S. The author slot
adapter changes no coefficient. B is the true internal route fiber
bound (L^4 from the companion centered-cell theorem).
-/
theorem actualRelativeHeldForestRegionCoefficient
    (cut : Paper.Lattice N) (V Vs : Config N.val)
    (forest : ActualAuxiliaryForestPaths N.val) (S : Finset (Link N.val))
    (B : ℕ)
    (hB : ∀ e ∈ S,
      (relativeReadFiber (actualAuxiliaryCommonForest forest) e).card ≤ B) :
    (∑ k : (↥(actualRelativeSelectedSites forest S)) → Key,
      ∏ j : ↥(actualRelativeSelectedSites forest S),
        ‖(relativeReindexTerm cut (localTerm j.val
          (relTree V Vs (actualAuxiliaryCommonForest forest) j.val) (k j))).1‖) ≤
      ((8^12 : ℝ) * (Nat.factorial 12 : ℝ)) ^ (S.card * B) := by
  calc
    _ ≤ ((8^12 : ℝ) * (Nat.factorial 12 : ℝ)) ^
        Fintype.card (↥(actualRelativeSelectedSites forest S)) := by
      exact localRegion_absCoefficientBound
        (fun j : ↥(actualRelativeSelectedSites forest S) => j.val)
        (fun j => relTree V Vs (actualAuxiliaryCommonForest forest) j.val)
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      rw [Fintype.card_coe]
      exact actualRelativeSelectedSites_card forest S B hB

theorem actualRelativeHeldForestRegionLength
    (cut : Paper.Lattice N) (V Vs : Config N.val)
    (forest : ActualAuxiliaryForestPaths N.val) (S : Finset (Link N.val))
    (B : ℕ)
    (hB : ∀ e ∈ S,
      (relativeReadFiber (actualAuxiliaryCommonForest forest) e).card ≤ B)
    (k : (↥(actualRelativeSelectedSites forest S)) → Key) :
    (∑ j : ↥(actualRelativeSelectedSites forest S),
      (relativeReindexTerm cut (localTerm j.val
        (relTree V Vs (actualAuxiliaryCommonForest forest) j.val) (k j))).2.length) ≤
      48 * (S.card * B) := by
  calc
    _ ≤ 48 * Fintype.card (↥(actualRelativeSelectedSites forest S)) := by
      simpa [relativeReindexTerm] using
        localRegion_wordLength
          (fun j : ↥(actualRelativeSelectedSites forest S) => j.val)
          (fun j => relTree V Vs (actualAuxiliaryCommonForest forest) j.val) k
    _ ≤ _ := by
      rw [Fintype.card_coe]
      exact Nat.mul_le_mul_left 48
        (actualRelativeSelectedSites_card forest S B hB)

/-- Select the actual POTENTIAL relative tree sites directly from
the true changed-link roster. Original single-lattice Q regions
precede these onsite rotations in the SAME whole physical CAR word.
-/
def actualRelativeHeldForestCAR
    (cut : Paper.Lattice N) (V Vs : Config N.val)
    (forest : ActualAuxiliaryForestPaths N.val) (S : Finset (Link N.val))
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N)))) :
    ActualComparisonClifford (Paper.Component N) :=
  actualWholeComparisonCAR
    (prior ++ (actualRelativeSelectedSites forest S).toList.map
      (actualRelativeBankFromHeldForest cut V Vs forest))

def actualRelativeHeldForestSymbol
    (cut : Paper.Lattice N) (V Vs : Config N.val)
    (forest : ActualAuxiliaryForestPaths N.val) (S : Finset (Link N.val))
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N)))) :
    ActualComparisonExterior (Paper.Component N) :=
  actualComparisonSymbolMap (actualRelativeHeldForestCAR cut V Vs forest S prior)

/-- Corrected held pair client: use precisely its native independently
repaired Vstar and SAME true forest; no arbitrary relative frame list.
Call with actualCorrectedHeldNativeRepairPair above. -/
def actualCorrectedHeldPairRelativeSymbol {m : ℕ} [NeZero m]
    (cut : Paper.Lattice N) (V : Config N.val)
    (P : ActualCorrectedHeldNativePair N.val m)
    (forest : ActualAuxiliaryForestPaths N.val) (S : Finset (Link N.val))
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N)))) :
    ActualComparisonExterior (Paper.Component N) :=
  actualRelativeHeldForestSymbol cut V P.original.Vstar forest S prior

end AuthorBank

end Step17Source.Occupied.Marked.CorrectedPair
#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualCorrectedOriginalPair_identity
#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualCorrectedHeldPairLinkCap
#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualCorrectedHeldPairRoot
#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualRelativeSelectedSites_card

#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualCorrectedHeldPairPathCap

#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualRelativeSelectedSites_covers

#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualRelativeHeldForestRegionCoefficient
#print axioms Step17Source.Occupied.Marked.CorrectedPair.actualRelativeHeldForestRegionLength
