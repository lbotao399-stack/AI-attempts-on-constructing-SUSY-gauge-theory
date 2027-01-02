import TargetLocalNoise.Fluctuation

/-! Anchor estimates at a noisy point. Only the value, first derivative and horizontal second variation of the old scalar at zero enter. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem origin {F : X → Y} {A : E → X} {M r d s : ℝ}
    (hf : ∀ x ∈ segment ℝ 0 (A 0), Outer F x M) (ha : Inner A 0 r d)
    (hw : ‖A 0‖ ≤ d) (hr : r ≤ 1)
    (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    (h2 : ‖iteratedFDeriv ℝ 2 (F ∘ fderiv ℝ A 0) 0‖ ≤ M * (s+d)^2) :
    ‖iteratedFDeriv ℝ 0 (F ∘ A) 0‖ ≤ M * loss d ∧
    ‖iteratedFDeriv ℝ 1 (F ∘ A) 0‖ ≤ M * loss d ∧
    ‖iteratedFDeriv ℝ 2 (F ∘ A) 0‖ ≤ 2 * M * s^2 + 4 * M * loss d := by
  have fw := hf _ (right_mem_segment _ _ _)
  have m := (norm_nonneg _).trans (fw.2 0 (by decide))
  have d0 := (norm_nonneg _).trans hw
  refine ⟨?_,?_,?_⟩
  · rw [norm_iteratedFDeriv_zero,Function.comp_apply]
    exact (segment_value hf h0).trans (mul_le_mul_of_nonneg_left
      (hw.trans (by simpa using book d0 (Nat.zero_le 5))) m)
  · rw [norm_iteratedFDeriv_one,fderiv_comp _ (fw.1.differentiableAt (by norm_num))
      (ha.1.differentiableAt (by norm_num))]
    have he := (segment_slope hf h1).trans (mul_le_mul_of_nonneg_left hw m)
    have hp : ‖fderiv ℝ A 0‖ ≤ 1+d := ha.2.1.trans (by linarith)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul he hp (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using book d0 (by decide : 1 ≤ 5)) m
  · refine (norm_le_norm_sub_add _ _).trans
      ((add_le_add (fluctuation hf ha hw hr) h2).trans ?_)
    have h : (s+d)^2 ≤ 2 * s^2 + 2 * loss d := by
      nlinarith [book d0 (by decide : 1 ≤ 5), sq_nonneg (s-d)]
    linarith [mul_le_mul_of_nonneg_left h m]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.origin
