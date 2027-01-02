import BlockNoise.Composition

/-! Composition agrees pointwise with two successive coarse integrations of the same signed density. This justifies regrouping steps after freezing any final output. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
variable {k : ℕ} (Q : Config m → Config k → ℝ) (t : Transition P) (s : Transition Q)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Config n → E) (hf : Integrable f (linkMeasure n))

include t s hf in
theorem iterate : push (compose P Q) f = push Q (push P f) := by
  funext W
  haveI := finite n
  haveI := finite m
  let H := fun U V => Q V W • P U V • f U
  have a : Integrable (Function.uncurry H) ((linkMeasure n).prod (linkMeasure m)) := by
    obtain ⟨C,b⟩ := s.bounded
    refine (both P t f hf).bdd_smul (φ:=fun z => Q z.2 W) C
      ((entry Q s W).comp measurable_snd).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (s.pos z.2 W).le).trans_le (b _ _)
  refine Eq.trans ?_ ((integral_integral_swap a).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change (∫ V, Q V W • P U V ∂linkMeasure m) • f U =
      ∫ V, Q V W • P U V • f U ∂linkMeasure m
    simp only [smul_smul,smul_eq_mul,integral_smul_const]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    exact integral_smul (Q V W) (fun U => P U V • f U)

include t s in
theorem assoc {l : ℕ} (R : Config k → Config l → ℝ) (r : Transition R) :
    compose (compose P Q) R = compose P (compose Q R) := by
  funext U
  exact (iterate Q R s r (P U) (outgoing P t U)).symm

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.iterate
#print axioms XuGap.BlockNoise.assoc
