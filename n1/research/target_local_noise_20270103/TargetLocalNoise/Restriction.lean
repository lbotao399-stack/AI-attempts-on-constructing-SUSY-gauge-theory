import TargetLocalNoise.Measured

/-! Restrict the paired linear calculation to its tangent column. Only the second derivative acquires the nonlinear acceleration term. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open TargetLocalWard
theorem projected {F : X → Y} {y : X} {M : ℝ} {k : ℕ} (D : E →L[ℝ] X)
    (hf : ContDiffAt ℝ 6 F y) (hk : k ≤ 6)
    (h : ‖iteratedFDeriv ℝ k (F ∘ liftPair y D) (1,0)‖ ≤ M) (v : Fin k → E) :
    ‖iteratedFDeriv ℝ k F y (fun i => D (v i))‖ ≤ M * ∏ i, ‖v i‖ := by
  have hb := ((iteratedFDeriv ℝ k (F ∘ liftPair y D) (1,0)).le_opNorm
    (fun i => ((0:ℝ),v i))).trans (mul_le_mul_of_nonneg_right h
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  rw [linear_jet _ (by rw [pair_end]; exact hf) hk, pair_end,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at hb
  simpa [pair_apply,Prod.norm_def] using hb

theorem restrict_low {F : X → Y} {A : E → X} {z : E} {M r d q : ℝ}
    (hf : Outer F (A z) M) (ha : Inner A z r d)
    (hc : ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (F ∘ liftPair (A z) (fderiv ℝ A z)) (1,0)‖ ≤ q)
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (F ∘ A) z‖ ≤ q + M*d := by
  have m0 := (norm_nonneg _).trans (hf.2 1 (by decide))
  have d0 := (norm_nonneg _).trans (ha.2.2 2 le_rfl (by decide))
  have e := le_add_of_nonneg_right (a:=q) (mul_nonneg m0 d0)
  interval_cases k
  · rw [norm_iteratedFDeriv_zero,Function.comp_apply]
    have h := hc 0 (by decide)
    rw [norm_iteratedFDeriv_zero,Function.comp_apply,pair_end] at h
    exact h.trans e
  · refine le_trans ?_ e
    rw [norm_iteratedFDeriv_one,fderiv_comp _ (hf.1.differentiableAt (by norm_num))
      (ha.1.differentiableAt (by norm_num))]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hc 1 (by decide)))
      fun u => ?_
    simpa only [iteratedFDeriv_one_apply,Fin.prod_univ_one,ContinuousLinearMap.comp_apply] using
      projected (fderiv ℝ A z) hf.1 (by decide : 1 ≤ 6) (hc 1 (by decide)) (fun _ => u)
  · have q0 := (norm_nonneg _).trans (hc 2 (by decide))
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [second hf.1 ha.1,add_comm q,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (projected (fderiv ℝ A z) hf.1 (by decide : 2 ≤ 6) (hc 2 le_rfl) v))
    have h1 := hf.2 1 (by decide)
    rw [norm_iteratedFDeriv_one] at h1
    refine ((fderiv ℝ F (A z)).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul h1 (((iteratedFDeriv ℝ 2 A z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (ha.2.2 2 le_rfl (by decide))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))) (norm_nonneg _) m0

end
end TargetLocalNoise

#print axioms TargetLocalNoise.projected
#print axioms TargetLocalNoise.restrict_low
