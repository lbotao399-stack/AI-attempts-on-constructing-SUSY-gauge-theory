import ChiralLaw
import ChiralSpin

/-! # A joint bound preserved under positive transport of contractions

The three entries are the unnormalised vacuum, two strengths and
two chiral bilinears. Vanishing vacuum fibres are allowed.
-/
namespace Paper.Occupied
open MeasureTheory
open scoped ComplexOrder
noncomputable section

def ChiralBound (z y b : ℂ) : Prop := 0 ≤ z ∧ 0 ≤ b ∧ 4 * ‖y‖^2 ≤ ‖z‖ * ‖b‖

namespace ChiralBound
variable {z y b : ℂ}

theorem smul (h : ChiralBound z y b) {r : ℝ} (hr : 0 ≤ r) :
    ChiralBound (r • z) (r • y) (r • b) := by
  simp only [Complex.real_smul]
  have h' := Complex.zero_le_real.mpr hr
  refine ⟨mul_nonneg h' h.1, mul_nonneg h' h.2.1, ?_⟩
  rw [norm_mul,norm_mul,norm_mul,mul_pow,mul_left_comm,
    mul_mul_mul_comm ‖(r : ℂ)‖ ‖z‖,← sq]
  exact mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg _)

theorem ratio (h : ChiralBound z y b) : 4 * ‖y/z‖^2 ≤ ‖b/z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [norm_div,norm_div,div_pow,← mul_div_assoc,
    div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz)) (norm_pos_iff.mpr hz)]
  exact (mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg _)).trans_eq (by ring)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Z Y B : α → ℂ}

private theorem nonneg_integral {f : α → ℂ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    0 ≤ (∫ x, f x ∂μ) ∧ ‖∫ x, f x ∂μ‖ = ∫ x, ‖f x‖ ∂μ := by
  have he : (∫ x, f x ∂μ) = ((∫ x, ‖f x‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (hf.mono fun _ hx => Complex.eq_coe_norm_of_nonneg hx)
  rw [he, Complex.zero_le_real, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun _ => norm_nonneg _)]
  exact ⟨integral_nonneg fun _ => norm_nonneg _,rfl⟩

theorem integral (h : ∀ᵐ x ∂μ, ChiralBound (Z x) (Y x) (B x))
    (hz : Integrable Z μ) (hy : Integrable Y μ) (hb : Integrable B μ) :
    ChiralBound (∫ x, Z x ∂μ) (∫ x, Y x ∂μ) (∫ x, B x ∂μ) := by
  obtain ⟨hz₁,hz₂⟩ := nonneg_integral (h.mono fun _ hx => hx.1)
  obtain ⟨hb₁,hb₂⟩ := nonneg_integral (h.mono fun _ hx => hx.2.1)
  refine ⟨hz₁,hb₁,?_⟩
  rw [hz₂,hb₂]
  have hu := integral_geometric_bound (by norm_num : (0 : ℝ) ≤ 1) hz.norm hb.norm
    (hy.norm.const_mul 2) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => mul_nonneg (by norm_num) (norm_nonneg _)) (by
      filter_upwards [h] with x hx
      change 2 * ‖Y x‖ ≤ 1 * Real.sqrt (‖Z x‖ * ‖B x‖)
      rw [one_mul]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num]
      exact hx.2.2)
  rw [integral_const_mul,one_mul] at hu
  have hn := (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm Y)
    (by norm_num : (0:ℝ) ≤ 2)).trans hu
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg _)) hn 2
  rw [Real.sq_sqrt (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)), mul_pow, show (2:ℝ)^2 = 4 by norm_num] at hsq
  exact hsq

end ChiralBound

variable {N : ℕ+} (cut : Lattice N) (V : GaugeField (N*2))
theorem strength_chiral_bound (hu : Regular (fermionLinks V)) {k : ℤ}
    (hk : latticeIndex cut (fermionLinks V) = 4*k)
    (x y : Lattice N) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4) :
    ChiralBound (amplitude cut (fermionLinks V) 1)
      (amplitude cut (fermionLinks V)
        (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ γ)))
      (amplitude cut (fermionLinks V)
        (latticeField x V (.bilinear (decide (α.val < 2))) *
          latticeField y V (.bilinear (decide (γ.val < 2))))) := by
  have hz : amplitude cut (fermionLinks V) 1 = gluinoIntegral cut (fermionLinks V) 0 0 := by
    rw [amplitude,map_one,YM.CF.act_one,physical_vacuum _ _ hu]
  rw [hz]
  exact ⟨gluino_nonneg cut _ hu, double_chiral_nonneg cut _ hu V
    (x,decide (α.val < 2)) (y,decide (γ.val < 2)) hd,
    physical_strength_index_bound cut V hu hk x y ρ σ α τ υ γ hd⟩
end
end Paper.Occupied
