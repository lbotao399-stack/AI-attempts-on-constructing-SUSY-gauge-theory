import SoftRank.Factors

/-! Determinant of the smoothed energy in the original unordered basis. -/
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

def filtered (U : Config n) (m t : ℝ) (p : ℕ) :=
  (star (massive U m) * massive U m)^p + ((t^(2*p):ℝ):ℂ) • (1 : Op n)

theorem lift_frame (ha : gaugeDensity β U ≠ 0) (m t : ℝ) (p : ℕ) :
    filtered U m t p = spec (energyFrame U) (lift m t p ∘ energyEigen U) := by
  have e : lift m t p ∘ energyEigen U =
      (raised m ∘ energyEigen U)^p + t^(2*p) • (1 : Slot n → ℝ) := by
    funext i
    simp [lift]
  rw [filtered,massive_energy ha m,e,spec_add,spec_smul,
    spec_pow _ (energyFrame_unitary_left U) (energyFrame_unitary_right U),
    spec_one _ (energyFrame_unitary_right U)]

theorem frame_det (U : Config n) (f : Slot n → ℝ) :
    (spec (energyFrame U) f).det = ↑(∏ i, f i) := by
  have d := congrArg Matrix.det (energyFrame_unitary_left U)
  rw [det_mul,det_one] at d
  rw [spec,det_mul,det_mul,det_diagonal,Complex.ofReal_prod]
  rw [mul_comm,← mul_assoc,d,one_mul]

theorem lift_volume (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (hb : m ≤ 1) (t : ℝ) (p : ℕ) :
    ‖(filtered U m t p).det‖ = ∏ i, lift m t p (energyEigen U i) := by
  rw [lift_frame ha,frame_det,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · rfl
  · exact prod_nonneg fun i _ => lift_nonneg hm hb (energy_eigen_nonnegative U i) t p

#print axioms SoftRank.filtered
#print axioms SoftRank.lift_frame
#print axioms SoftRank.frame_det
#print axioms SoftRank.lift_volume

end SoftRank
end
