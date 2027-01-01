import Mathlib

noncomputable section

open Set Metric

open scoped SchwartzMap ContDiff ENat

namespace XuGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem actualCompactMultiplier_temperate (P : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] E)
    (g : E → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (g ∘ P).HasTemperateGrowth := by
  refine ⟨hg.comp P.contDiff,?_⟩
  intro n
  have hh : HasCompactSupport (fun x => ‖iteratedFDeriv ℝ n g x‖) :=
    (hc.iteratedFDeriv (𝕜:=ℝ) n).norm
  have hcont := (hg.continuous_iteratedFDeriv
    (show (n : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨C,hC⟩ := hh.exists_bound_of_continuous hcont
  refine ⟨0,|C| * ‖P‖^n,fun x => ?_⟩
  rw [P.iteratedFDeriv_comp_right hg x (show (n : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top),pow_zero,mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (le_trans (by simp) (hC (P x))) (le_abs_self _)

end XuGap
