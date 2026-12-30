import SoftRank.NativeLift

/-! Read the inverse-filter trace in the same native basis as the rank and pressure. -/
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

theorem lift_pos (ha : 0 ≤ m) (hb : m ≤ 1) (ht : 0 < t)
    {d : ℝ} (hd : 0 ≤ d) (p : ℕ) : 0 < lift m t p d :=
  add_pos_of_nonneg_of_pos (pow_nonneg (raised_nonneg ha hb hd) _) (pow_pos ht _)

def resolvent (U : Config n) (m t : ℝ) (p : ℕ) :=
  spec (energyFrame U) (fun i => (lift m t p (energyEigen U i))⁻¹)

theorem resolvent_right (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (hb : m ≤ 1) (ht : 0 < t) (p : ℕ) :
    filtered U m t p * resolvent U m t p = 1 := by
  rw [lift_frame ha,resolvent,spec_mul _ (energyFrame_unitary_left U)]
  have e : (lift m t p ∘ energyEigen U) * (fun i => (lift m t p (energyEigen U i))⁻¹) = 1 := by
    funext i
    exact mul_inv_cancel₀ (lift_pos hm hb ht (energy_eigen_nonnegative U i) p).ne'
  rw [e,spec_one _ (energyFrame_unitary_right U)]

theorem resolvent_trace (U : Config n) (m t : ℝ) (p : ℕ) :
    (resolvent U m t p).trace.re = ∑ i, (lift m t p (energyEigen U i))⁻¹ := by
  rw [resolvent,spec,trace_mul_comm,← Matrix.mul_assoc,energyFrame_unitary_left,
    Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]

#print axioms SoftRank.lift_pos
#print axioms SoftRank.resolvent
#print axioms SoftRank.resolvent_right
#print axioms SoftRank.resolvent_trace

end SoftRank
end
