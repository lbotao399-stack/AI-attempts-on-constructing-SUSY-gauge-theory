import SelectedSector.PulseIntegral

/-! Only points seen by the outer cutoff need time derivatives. Inversion at zero cancels the constant after spatial integration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {h R C : ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

theorem outer_pulse (hh : 0 ≤ h) (hr : 0 < R)
    (hi : Integrable χ) (symm : ∀ z, χ (-z) = χ z)
    (odd : ∀ z, f 0 (-z) = -f 0 z)
    (integrable : ∀ t ∈ Icc 0 (8*h), Integrable (fun z => χ (R⁻¹ • z) * f t z))
    (reg : ∀ z, χ (R⁻¹ • z) ≠ 0 → ∃ g : ℕ → ℝ → ℝ,
      g 0 = (fun t => f t z) ∧
      (∀ k < 4, ∀ t ∈ Icc 0 (8*h), HasDerivAt (g k) (g (k+1) t) t) ∧
      ∀ t ∈ Icc 0 (8*h), |g 4 t| ≤ C) :
    |reflectedPulse h (fun t => ∫ z, χ (R⁻¹ • z) * f t z)| ≤
      (16*C*h^4)*(R^3 * ∫ z, |χ z|) := by
  let F := fun t z => χ (R⁻¹ • z) * f t z
  have vi : ∀ t ∈ Icc h (8*h), Integrable (F t) :=
    fun t ht => integrable t ⟨hh.trans ht.1,ht.2⟩
  have v₀ : Integrable (F 0) := integrable 0 ⟨le_rfl,by positivity⟩
  have zero : ∫ z, F 0 z = 0 := odd_integral (by
    intro z
    simp only [F,smul_neg,symm,odd,mul_neg])
  change |reflectedPulse h (fun t => ∫ z, F t z)| ≤ _
  rw [pulse_integral hh vi,← sub_zero (∫ z, reflectedPulse h (fun t => F t z)),
    ←zero,←integral_sub (pulse_integrable hh vi) v₀,←Real.norm_eq_abs]
  have scale := Measure.integral_comp_inv_smul_of_nonneg volume (fun z => |χ z|) hr.le
  rw [finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] at scale
  rw [← scale,← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hi.abs.comp_smul (inv_ne_zero hr.ne')).const_mul _) ?_
  filter_upwards with z
  simp only [Real.norm_eq_abs,F]
  rw [pulse_scale h _ (fun t => f t z),←mul_sub,abs_mul,mul_comm (16*C*h^4)]
  by_cases hz : χ (R⁻¹ • z) = 0
  · simp [hz]
  obtain ⟨g,hg,d,p⟩ := reg z hz
  have b := pulse_remainder hh g d p
  rw [hg] at b
  exact mul_le_mul_of_nonneg_left b (abs_nonneg _)

#print axioms XuGap.SelectedSector.outer_pulse
end XuGap.SelectedSector
