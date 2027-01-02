import CoreNorm
/-! # Passing a pointwise estimate through the exact sixth moment -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section

theorem core_relative_bound {f g : SU2 → ℝ}
    (hf : Measurable f ∧ ∃ C : ℝ, ∀ h, ‖f h‖ ≤ C)
    (hg : Measurable g ∧ ∃ C : ℝ, ∀ h, ‖g h‖ ≤ C)
    {A E R : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hp : ∀ h, |f h - g h| ^ 6 ≤ (A * E) ^ 6 * f h ^ 6 + R)
    (hr : R ≤ E ^ 6 * ∫ h, f h ^ 6 ∂haar) :
    faceSixthNorm (fun h => |f h - g h|) ≤ (A+1)*E * faceSixthNorm f := by
  have hi : Integrable (fun h => |f h - g h| ^ 6) haar := by
    apply hiddenSix_integrable
    obtain ⟨C,hC⟩ := hf.2
    obtain ⟨D,hD⟩ := hg.2
    refine ⟨by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hf.1.sub hg.1).norm,
      C+D,fun h => ?_⟩
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le ..).trans (add_le_add (hC h) (hD h))
  have hfn := faceSixthNorm_nonneg f
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  rw [faceSixthNorm_pow,mul_pow,faceSixthNorm_pow]
  have hb := (hiddenSix_integrable hf).const_mul ((A*E)^6)
  refine (integral_mono hi (hb.add (integrable_const R)) hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hb (integrable_const R),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  refine (add_le_add le_rfl hr).trans ?_
  rw [← add_mul,show (A+1)*E = A*E + E by ring]
  exact mul_le_mul_of_nonneg_right (pow_add_pow_le (by positivity) he
    (by decide : (6:ℕ) ≠ 0)) (integral_nonneg fun _ => by positivity)

end
end Paper.Occupied
