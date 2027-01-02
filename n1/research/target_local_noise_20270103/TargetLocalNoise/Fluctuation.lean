import TargetLocalNoise.Second

/-! Subtract the Hessian at the identity but keep the measured slope. This estimates the entire second variation error at the origin. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open TargetLocalWard
theorem fluctuation {F : X → Y} {A : E → X} {M r d : ℝ}
    (hf : ∀ x ∈ segment ℝ 0 (A 0), Outer F x M) (ha : Inner A 0 r d)
    (hw : ‖A 0‖ ≤ d) (hr : r ≤ 1) :
    ‖iteratedFDeriv ℝ 2 (F ∘ A) 0 - iteratedFDeriv ℝ 2 (F ∘ fderiv ℝ A 0) 0‖ ≤
      2 * M * loss d := by
  have f0 := hf _ (left_mem_segment _ _ _)
  have fw := hf _ (right_mem_segment _ _ _)
  have m0 := (norm_nonneg _).trans (f0.2 0 (by decide))
  have d0 := (norm_nonneg _).trans hw
  have h1 : ‖fderiv ℝ F (A 0)‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one]
    exact fw.2 1 (by decide)
  have h2 := ha.2.2 2 le_rfl (by decide)
  have hp : ‖fderiv ℝ A 0‖ ≤ 1+d := ha.2.1.trans (by linarith)
  have h3 := (increment hf (by decide : 2 < 6)).trans (mul_le_mul_of_nonneg_left hw m0)
  have l0 := loss_pos d0
  rw [linear_jet _ (by simpa using f0.1) (by decide),map_zero]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [sub_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    second fw.1 ha.1,add_sub_assoc,← sub_apply]
  let P := ∏ i, ‖v i‖
  have pp : 0 ≤ P := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have left : ‖fderiv ℝ F (A 0) (iteratedFDeriv ℝ 2 A 0 v)‖ ≤ M * d * P := by
    refine ((fderiv ℝ F (A 0)).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul h1 (((iteratedFDeriv ℝ 2 A 0).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h2 pp)) (norm_nonneg _) m0
  have right := (two_bound (iteratedFDeriv ℝ 2 F (A 0) - iteratedFDeriv ℝ 2 F 0)
    (fderiv ℝ A 0) v).trans (show _ ≤ M * d * (1+d)^2 * P from
      mul_le_mul_of_nonneg_right (mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) hp 2)
        (by positivity) (by positivity)) pp)
  refine (norm_add_le _ _).trans ((add_le_add left right).trans ?_)
  have h0 : d ≤ loss d := by simpa using book d0 (Nat.zero_le 5)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ pp
  nlinarith [mul_le_mul_of_nonneg_left h0 m0,
    mul_le_mul_of_nonneg_left (book d0 (by decide : 2 ≤ 5)) m0]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.fluctuation
