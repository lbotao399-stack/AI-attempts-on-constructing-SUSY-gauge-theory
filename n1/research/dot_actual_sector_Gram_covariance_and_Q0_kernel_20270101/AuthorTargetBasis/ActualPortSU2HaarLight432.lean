import ActualPortSU2TopologicalEquiv432
import YM.Wilson.Law

/-! Exact normalized Haar in the literal target defining-matrix
group. The target Haar definition is haarMeasure ⊤ and the same
Borel instance; here its compactness follows from the native group
isomorphism instead of a separate compactness proof. -/
namespace Paper
open Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 200000

local instance : ContinuousInv TargetMatrixSU2 := ⟨by
  have : Continuous fun g : TargetMatrixSU2 => star g.val := continuous_subtype_val.star
  exact this.subtype_mk _⟩
local instance : IsTopologicalGroup TargetMatrixSU2 where
local instance : CompactSpace TargetMatrixSU2 := by
  refine isCompact_univ_iff.mp ?_
  have h:=isCompact_univ.image actualPortSU2MatrixContinuousLight432
  simpa [Set.image_univ, actualPortSU2MatrixEquiv432.surjective.range_eq] using h
local instance : SecondCountableTopology TargetMatrixSU2 :=
  inferInstanceAs (SecondCountableTopology {A : Fin 2 → Fin 2 → ℂ // A ∈ (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))})
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩

def actualPortTargetHaarLight432 : Measure TargetMatrixSU2 := Measure.haarMeasure ⊤
local instance : actualPortTargetHaarLight432.IsHaarMeasure := by unfold actualPortTargetHaarLight432;infer_instance
local instance : IsProbabilityMeasure actualPortTargetHaarLight432 := ⟨by
  simpa [actualPortTargetHaarLight432] using Measure.haarMeasure_self (K₀:=(⊤:TopologicalSpace.PositiveCompacts TargetMatrixSU2))⟩

theorem actualPortSU2MatrixHaarLight432 :
    Measure.map actualPortSU2MatrixEquiv432 YM.CF.SU.group.probHaar = actualPortTargetHaarLight432 := by
  letI : (Measure.map actualPortSU2MatrixEquiv432 YM.CF.SU.group.probHaar).IsHaarMeasure :=
    actualPortSU2MatrixEquiv432.isHaarMeasure_map _ actualPortSU2MatrixContinuousLight432 actualPortSU2MatrixInverseContinuousLight432
  letI : IsProbabilityMeasure (Measure.map actualPortSU2MatrixEquiv432 YM.CF.SU.group.probHaar) :=
    Measure.isProbabilityMeasure_map actualPortSU2MatrixContinuousLight432.measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end
end Paper
#print axioms Paper.actualPortSU2MatrixHaarLight432
