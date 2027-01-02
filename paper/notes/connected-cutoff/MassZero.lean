import MassRadius

/-! # Polynomial mass comparison is equivalent to a zero-free power disk -/
namespace Paper.Occupied
open MeasureTheory Filter
noncomputable section
variable (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
variable (cut : ∀ j, Lattice (n j)) (μ : ∀ j, Measure (GaugeField (n j * 2)))
variable [∀ j, IsFiniteMeasure (μ j)]
variable (h : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j, Regular (fermionLinks U))
variable (h0 : ∀ᶠ j in atTop, 0 < massPartition (cut j) (μ j) 0)
include hn h h0

theorem mass_disk_iff :
    (∃ (m : ℕ → ℝ) (b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j in atTop,
      0 < m j ∧ m j ≤ 1 ∧ (m j)⁻¹ ≤ ((n j).val:ℝ)^b ∧
      massPartition (cut j) (μ j) (m j) / massPartition (cut j) (μ j) 0 ≤
        C * ((n j).val:ℝ)^d) ↔
    (∃ b : ℕ, ∀ᶠ j in atTop, ∀ z : ℂ, ‖z‖ < (((n j).val:ℝ)^b)⁻¹ →
      (massVacuum (cut j) (μ j)).eval₂ (algebraMap ℝ ℂ) z ≠ 0) := by
  constructor
  · rintro ⟨m,b,d,C,hc,hv⟩
    have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    refine ⟨b+(d+1),?_⟩
    filter_upwards [h,h0,hv,ht.eventually (eventually_ge_atTop C)] with j hj hj0 hjv hjc
    intro z hz
    apply mass_disk_of_ratio (cut j) hj hj0 hjv.1 hjv.2.2.2
    have hn' : 0 < ((n j).val:ℝ) := by exact_mod_cast (n j).pos
    have hm : (((n j).val:ℝ)^b)⁻¹ ≤ m j := inv_le_of_inv_le₀ hjv.1 hjv.2.2.1
    apply le_trans _ hm
    apply (mul_le_mul (show C * ((n j).val:ℝ)^d ≤ ((n j).val:ℝ)^(d+1) by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hjc (by positivity))
        hz.le (norm_nonneg z) (by positivity)).trans
    rw [pow_add _ b (d+1),mul_inv,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
  rintro ⟨b,hz⟩
  refine ⟨fun j => (((n j).val:ℝ)^(b+5))⁻¹,b+5,0,Real.exp 1,(Real.exp_pos _).le,?_⟩
  filter_upwards [h,h0,hz,hn.eventually (eventually_ge_atTop 6)] with j hj hj0 hjz hjn
  obtain ⟨a,a',a''⟩ := inverse_power_mass (n j) (b+5)
  refine ⟨a,a',a'',?_⟩
  rw [pow_zero,mul_one]
  exact mass_ratio_of_power_disk (cut j) hj hj0 hjn hjz

end
end Paper.Occupied
