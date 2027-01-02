import BlockNoise.Density

/-! Instantiate the transition using the complete physical site/bond tuple and its actual Wilson density. The geometric inputs are finite path identities, small thresholds and eligibility. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
open ActualOldReverseRawTaggedPredictor432
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable [Fintype Patch] [Fintype Order] [Fintype TagB] [Fintype Box]
    [Fintype TagA] [Fintype Edge] [Fintype Face]
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (hδ : G.δQ ≤ 1) (β κ : ℝ)
variable [Nonempty TagA] [Nonempty TagB] [Nonempty Box]
variable (cover : ∀ (U : Config n) (y : Site m),
  ¬rawSiteOK432 G U y → ∃ t, rawSiteEligible432 G U y t)
variable (h : 0 ≤ β*κ)
variable [Nonempty Order] (R : NativeTags.Paired G)

include R h cover in
theorem raw : Transition (forward G hδ β κ) where
  joint := measurable G hδ β κ R
  section_cont := continuous_section G hδ β κ
  pos U V := (floor_pos β κ m).trans_le (bounds G hδ β κ cover h U V).1
  total U := mass G hδ β κ U (cover U)
  bounded := ⟨upper β κ m,fun U V => (bounds G hδ β κ cover h U V).2⟩

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.raw
