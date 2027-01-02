import MassLaw
import MassNumeric

/-! # A necessary and sufficient coefficient estimate for the heat comparison

Every bound here is on one and the same finite gauge law. The distinction
between a bound for each fixed order and a bound for the entire polynomial
is essential.
-/
namespace Paper.Occupied
open MeasureTheory Filter
noncomputable section
variable {N : ℕ+} (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
variable (h0 : 0 < massPartition cut μ 0) {C : ℝ} (hc : 0 ≤ C) {b d : ℕ}

include h h0 hc in
theorem mass_coeff_of_ratio {m : ℝ} (hm : 0 < m) (hi : m⁻¹ ≤ (N.val:ℝ)^b)
    (hv : massPartition cut μ m / massPartition cut μ 0 ≤ C * (N.val:ℝ)^d) :
    ∀ i ≤ 6*N.val^4, massCoeff cut μ i ≤ C * (N.val:ℝ)^(d+b*i) * massPartition cut μ 0 := by
  have hs := (div_le_iff₀ h0).mp hv
  rw [mass_partition_expansion cut h hm.le,mass_partition_zero cut h] at hs
  rw [mass_partition_zero cut h]
  exact mass_coeff_of_sum hm hi (massCoeff_nonneg cut h) hc hs

include h h0 hc in
theorem mass_ratio_of_coeff (hn : 2 ≤ N.val)
    (ha : ∀ i ≤ 6*N.val^4, massCoeff cut μ i ≤ C * (N.val:ℝ)^(d+b*i) * massPartition cut μ 0) :
    massPartition cut μ (((N.val:ℝ)^(b+1))⁻¹) / massPartition cut μ 0 ≤
      2*C * (N.val:ℝ)^d := by
  apply (div_le_iff₀ h0).mpr
  rw [mass_partition_expansion cut h (by positivity),mass_partition_zero cut h]
  rw [mass_partition_zero cut h] at ha
  exact mass_sum_of_coeff hn (massCoeff_nonneg cut h 0) hc ha

theorem inverse_power_mass (N : ℕ+) (b : ℕ) :
    0 < ((N.val:ℝ)^b)⁻¹ ∧ ((N.val:ℝ)^b)⁻¹ ≤ 1 ∧ (((N.val:ℝ)^b)⁻¹)⁻¹ ≤ (N.val:ℝ)^b := by
  have hN : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hN),by rw [inv_inv]⟩

end
end Paper.Occupied
