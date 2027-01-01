import TargetProductReadings.Exponential

/-! A linear phase and its frequency-dependent derivative bound. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def wavenumber (P : X →L[ℝ] E) (ξ : E) : X →L[ℝ] ℂ :=
  ((2 * (Real.pi : ℂ)) * Complex.I) •
    Complex.ofRealCLM.comp ((innerSL ℝ ξ).comp P)

theorem character_eq (P : X →L[ℝ] E) (ξ : E) :
    (fun x => wave (P x) ξ) = (fun x => Complex.exp (wavenumber P ξ x)) := by
  funext x
  rw [wave,Real.fourierChar_apply]
  congr 1
  simp only [wavenumber,smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,innerSL_apply_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem smooth_character (P : X →L[ℝ] E) (ξ : E) :
    ContDiff ℝ ∞ (fun x => wave (P x) ξ) := by
  rw [character_eq]
  exact (wavenumber P ξ).contDiff.cexp

theorem jet_character (P : X →L[ℝ] E) (ξ : E) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => wave (P y) ξ) x‖ ≤ ‖wavenumber P ξ‖^n := by
  rw [character_eq]
  have ht := congrFun (character_eq P ξ) x
  simpa only [← ht,wave_norm,mul_one] using exp_jet (wavenumber P ξ) x n

theorem wavenumber_le (P : X →L[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖wavenumber P ξ‖ ≤ C * ‖ξ‖ := by
  let a : ℂ := (2 * (Real.pi : ℂ)) * Complex.I
  refine ⟨‖a‖ * ‖Complex.ofRealCLM‖ * ‖innerSL ℝ (E := E)‖ * ‖P‖,by positivity,fun ξ => ?_⟩
  rw [wavenumber,norm_smul]
  refine le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)) ?_
  dsimp only [a]
  rw [show ∀ b c d e f : ℝ, b * c * d * e * f = b * (c * (d * f * e)) from
    fun _ _ _ _ _ => by ring]
  gcongr
  exact ((innerSL ℝ ξ).opNorm_comp_le P).trans
    (mul_le_mul_of_nonneg_right ((innerSL ℝ).le_opNorm ξ) (norm_nonneg _))

end
end TargetReconstruction.UniformOrder
