import MassVacuum
import MassDisk
import MassGrowth
import MassTail

/-! # Vacuum ratio from a zero-free disk of the unnormalized partition function -/
namespace Paper.Occupied
open MeasureTheory Filter
noncomputable section
variable {N : ℕ+} (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
variable (h0 : 0 < massPartition cut μ 0)
include h h0

theorem mass_ratio_of_disk {r m : ℝ} (hr : 0 < r)
    (hz : ∀ z : ℂ, ‖z‖ < r → (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0)
    (hm : 0 ≤ m) (hd : 6*(N.val:ℝ)^4*m ≤ r) :
    massPartition cut μ m / massPartition cut μ 0 ≤ Real.exp 1 := by
  apply (div_le_iff₀ h0).mpr
  rw [← massVacuum_eval cut h hm,← massVacuum_eval cut h le_rfl]
  refine mass_disk_bound _ (by rwa [massVacuum_eval cut h le_rfl]) hr hz hm ?_
  apply le_trans _ hd
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast massVacuum_degree cut μ) hm

theorem mass_ratio_of_power_disk (hn : 6 ≤ N.val) {b : ℕ}
    (hz : ∀ z : ℂ, ‖z‖ < ((N.val:ℝ)^b)⁻¹ →
      (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0) :
    massPartition cut μ (((N.val:ℝ)^(b+5))⁻¹) / massPartition cut μ 0 ≤ Real.exp 1 := by
  have hn' : (6:ℝ) ≤ N.val := by exact_mod_cast hn
  have hp : 0 < (N.val:ℝ) := by linarith
  refine mass_ratio_of_disk cut h h0 (by positivity) hz (by positivity) ?_
  rw [mul_inv_le_iff₀ (by positivity),pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul,
    pow_succ _ 4,mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left hn' (by positivity)

theorem mass_disk_of_ratio {m B : ℝ} (hm : 0 < m)
    (hv : massPartition cut μ m / massPartition cut μ 0 ≤ B) :
    ∀ z : ℂ, B * ‖z‖ ≤ m → (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  refine mass_zero_free_closed _ ?_ (massVacuum_nonneg cut h) hm ?_
  · rwa [massVacuum_eval cut h le_rfl]
  rw [massVacuum_eval cut h hm.le,massVacuum_eval cut h le_rfl]
  exact (div_le_iff₀ h0).mp hv

end
end Paper.Occupied
