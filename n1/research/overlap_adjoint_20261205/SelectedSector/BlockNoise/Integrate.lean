import BlockNoise.Raw

/-! The undivided incoming array is integrable. Domination by its norm proves integrability for each fixed output, and jointly for the two product Haar laws. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
variable (t : Transition P)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (hf : Integrable f (linkMeasure n))

def push (V : Config m) := ∫ U, P U V • f U ∂linkMeasure n

include t in
theorem entry (V : Config m) : Measurable fun U => P U V :=
  t.joint.comp (measurable_id.prodMk (measurable_const (a:=V)))

include t in
theorem size (C : ℝ) (b : ∀ U V, P U V ≤ C) (U : Config n) (V : Config m) :
    ‖P U V • f U‖ ≤ C * ‖f U‖ := by
  rw [norm_smul,Real.norm_of_nonneg (t.pos _ _).le]
  exact mul_le_mul_of_nonneg_right (b _ _) (norm_nonneg _)

include t hf in
theorem incoming (V : Config m) :
    Integrable (fun U => P U V • f U) (linkMeasure n) := by
  obtain ⟨C,b⟩ := t.bounded
  exact (hf.norm.const_mul C).mono'
    ((entry P t V).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U => size P t f C b U V)

include t hf in
theorem both :
    Integrable (fun x : Config n × Config m => P x.1 x.2 • f x.1)
      ((linkMeasure n).prod (linkMeasure m)) := by
  haveI := finite m
  obtain ⟨C,b⟩ := t.bounded
  have s := hf.comp_fst (linkMeasure m)
  exact (s.norm.const_mul C).mono'
    (t.joint.aestronglyMeasurable.smul s.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => size P t f C b x.1 x.2)

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.push
#print axioms XuGap.BlockNoise.entry
#print axioms XuGap.BlockNoise.size
#print axioms XuGap.BlockNoise.incoming
#print axioms XuGap.BlockNoise.both
