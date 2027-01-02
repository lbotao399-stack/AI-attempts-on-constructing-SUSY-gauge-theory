import BlockNoise.Bounds

/-! A positive normalized transition with continuous output sections. All its properties are supplied below by the specific raw predictor mixture. These conditions also make sense after composing several steps. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)

structure Transition : Prop where
  joint : Measurable (Function.uncurry P)
  section_cont : ∀ U, Continuous (P U)
  pos : ∀ U V, 0 < P U V
  total : ∀ U, (∫ V, P U V ∂linkMeasure m) = 1
  bounded : ∃ C : ℝ, ∀ U V, P U V ≤ C

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.Transition
