import SoftRank.Small

/-! The auxiliary pressure costs only the small physical-mass vacuum and a deterministic slot factor. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}

theorem tiny_pressure (ha : gaugeDensity β U ≠ 0) (s : ℝ) (hp : 0 < p) :
    pressure (kernel U 0) p s ≤ chargeCost n s * pressure (kernel U (testMass 0 s)) p 0 := by
  obtain ⟨hl,hh,_⟩ := tiny_mass s
  apply le_of_pow_le_pow_left₀ (show 4*p ≠ 0 by positivity)
    (mul_nonneg (chargeCost_pos _ _).le (pressure_nonneg _ _ _))
  rw [native_product ha le_rfl zero_le_one hp,mul_pow,native_product ha hl hh hp]
  have h : 0 ≤ ∏ i, lift (testMass 0 s) 0 p (energyEigen U i) :=
    prod_nonneg fun i _ => lift_nonneg hl hh (energy_eigen_nonnegative U i) _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (charge_bound n s p) h)
  rw [← prod_mul_distrib]
  exact prod_le_prod (fun i _ => lift_nonneg le_rfl zero_le_one (energy_eigen_nonnegative U i) _ _)
    fun i _ => tiny_factor s hp (energy_eigen_nonnegative U i)

theorem tiny_partition (β s : ℝ) (hp : 0 < p) :
    comparison β 0 p s n ≤ chargeCost n s * comparison β (testMass 0 s) p 0 n := by
  rw [comparison,comparison,← integral_const_mul]
  apply integral_mono (density_integrable _ _ _ _) ((density_integrable _ _ _ _).const_mul _)
  intro U
  dsimp only
  by_cases ha : gaugeDensity β U = 0
  · simp [density,ha]
  rw [density,density,mul_left_comm (chargeCost n s)]
  exact mul_le_mul_of_nonneg_left (tiny_pressure ha s hp) (density_nonneg β U)

#print axioms SoftRank.tiny_pressure
#print axioms SoftRank.tiny_partition

end SoftRank
end
