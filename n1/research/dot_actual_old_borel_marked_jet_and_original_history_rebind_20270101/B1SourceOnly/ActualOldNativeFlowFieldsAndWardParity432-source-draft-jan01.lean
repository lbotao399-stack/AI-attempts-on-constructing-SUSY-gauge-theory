import ActualOldBuildSameNativeFlowHistoryMap432
import WeightTurn.Glue
import LatticeDag.Ordered.Mean

/-! Same one chosen physical NativeFlow map. Exact active physical history
spin tests imply full literal parity of that constructed map, not merely
an exterior-kernel parity. This can supply WardInterpolation.OrderedParity
only where its R' is this same physical map. The actual Ward analytic
relative tests remain completely separate. -/
noncomputable section
open Filter Topology Set
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap OrderedIndex ReadingFit WeightTurn
open LevelFlow VisibleFlow NativeFlow
namespace ActualOldVisiblePhysical432

variable {tr : Trajectory}
variable (w : Width) (r q K : ℕ → ℕ) (s : Region)
variable (H : ∀ d i N, s d i N →
    History tr w d (r d) (q d) (q d+2*K d) N)

theorem actualNativePhysicalColumns_turn432
    (hTurn : ∀ d i N (hs : s d i N), PhysicalTurn (H d i N hs)) :
    turnActive s (actualNativePhysicalColumns432 w r q K s H) := by
  intro d v hv i N hs γ
  rw [actualNativePhysicalColumns_at432 w r q K s H d i N hs v,
      actualNativePhysicalColumns_at432 w r q K s H d i N hs (lQuarter v)]
  exact (H d i N hs).weighted.symmetry (hTurn d i N hs).rotates hv γ

theorem actualNativeAlignedParity432 (R : Renormalization tr) (h : OrderedIndex.Aligned R) :
    ∀ v, fam R (lpar v) = fpar (fam R v) := by
  intro v
  funext i N
  ext1 γ
  rw [LatticeDag.OneMap.fpar_apply]
  change fam R (lpar v) i N γ = LatticeDag.Symmetry.par (fam R v i N γ)
  rw [← LatticeCharacter.square,← LatticeCharacter.raw_square,
      h i N v γ,h i N (lQuarter v) γ]

theorem actualNativeBuildSameHistoryMapAligned432
    (B : Label →ₗ[ℂ] Raw) (hB : Lift B) (hRelease : Release s)
    (hTurn : ∀ d i N (hs : s d i N), PhysicalTurn (H d i N hs))
    (hDegree : ∀ d i N (hs : s d i N), degreeTest (H d i N hs).terminal d)
    (hCost : actualNativeTerminalUnitCost432 w r q K s H) :
    ∃ R : Renormalization tr,
      fam R=combine (switched s (actualNativePhysicalColumns432 w r q K s H) B) ∧
      Fixed R w r q K ∧ OrderedIndex.Aligned R ∧ ∀ v, fam R (lpar v)=fpar (fam R v) := by
  obtain ⟨R,hR,hFixed⟩ := actualNativeBuildSameHistoryMap432 w r q K s H B hB
    hRelease hTurn hDegree hCost
  have hA := (glued_turn hB hR).mpr (actualNativePhysicalColumns_turn432 w r q K s H hTurn)
  exact ⟨R,hR,hFixed,hA,actualNativeAlignedParity432 R hA⟩

variable {P : Programme}
variable (wP : Width) (rP qP KP : ℕ → ℕ) (sP : Region)
variable (HP : ∀ d i N, sP d i N →
    History P.tr wP d (rP d) (qP d) (qP d+2*KP d) N)

theorem actualNativeBuildSamePhysicalFields432
    (B : Label →ₗ[ℂ] Raw) (hB : Lift B) (hRelease : Release sP)
    (hTurn : ∀ d i N (hs : sP d i N), PhysicalTurn (HP d i N hs))
    (hDegree : ∀ d i N (hs : sP d i N), degreeTest (HP d i N hs).terminal d)
    (hCost : actualNativeTerminalUnitCost432 wP rP qP KP sP HP)
    (Rlive : Renormalization P.tr) (zlive : ℕ → ℕ → Label → GoT.Test → ℂ)
    (D : BoundsSplit.Notes P.tr) :
    ∃ o : Ordered.Fields P,
      o.R=Rlive ∧ o.z=zlive ∧ o.z0=meanO (atZero o.R0) ∧
      fam o.R0=combine (switched sP (actualNativePhysicalColumns432 wP rP qP KP sP HP) B) ∧
      Fixed o.R0 wP rP qP KP ∧ OrderedIndex.Aligned o.R0 ∧
      (∀ v, fam o.R0 (lpar v)=fpar (fam o.R0 v)) ∧ NullTwist.exteriorTest o.R0 D.G := by
  obtain ⟨R,hR,hFixed,hA,hPar⟩ := actualNativeBuildSameHistoryMapAligned432
    wP rP qP KP sP HP B hB hRelease hTurn hDegree hCost
  let o : Ordered.Fields P := ⟨Rlive,zlive,R,meanO (atZero R)⟩
  exact ⟨o,rfl,rfl,rfl,hR,hFixed,hA,hPar,hFixed.exterior D.G⟩

end ActualOldVisiblePhysical432
