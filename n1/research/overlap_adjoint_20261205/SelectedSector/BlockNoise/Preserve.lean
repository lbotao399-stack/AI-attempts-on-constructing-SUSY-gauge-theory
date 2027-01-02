import BlockNoise.Integrate

/-! The density propagated through the coarse array is continuous. Integrating out the same coarse array recovers each original integrated mark, with its sign, phase and ordering. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
variable (t : Transition P)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (hf : Integrable f (linkMeasure n))

include t hf in
theorem regular : Continuous (push P f) := by
  obtain ⟨C,b⟩ := t.bounded
  exact continuous_of_dominated
    (F:=fun V U => P U V • f U)
    (fun V => (incoming P t f hf V).aestronglyMeasurable)
    (fun V => Filter.Eventually.of_forall fun U => size P t f C b U V)
    (hf.norm.const_mul C)
    (Filter.Eventually.of_forall fun U => (t.section_cont U).smul continuous_const)

include t hf in
theorem propagate : Integrable (push P f) (linkMeasure m) := by
  haveI := finite m
  exact (regular P t f hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include t hf in
theorem preserve [CompleteSpace E] :
    (∫ V, push P f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  haveI := finite n
  haveI := finite m
  unfold push
  rw [← integral_integral_swap (f:=fun U V => P U V • f U) (both P t f hf)]
  simp_rw [integral_smul_const,t.total,one_smul]

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.regular
#print axioms XuGap.BlockNoise.propagate
#print axioms XuGap.BlockNoise.preserve
