import SeaRows.Weights
import SeaRows.Kernel

/-! The singular heights lie in the unit interval. The original cutoff law is therefore admissible for the massive bound, including the zero height. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

theorem present {c : ℝ} (hc : c ∈ spectrumRows U) : heightProjection U c ≠ 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  let c := Real.sqrt (energyEigen U i)
  let d := fun j => if decide (energyEigen U j = c^2) then (1:ℝ) else 0
  let V := energyFrame U
  intro hz
  have t : star V * heightProjection U c * V = 0 := by rw [hz,mul_zero,zero_mul]
  change star V * (V * Matrix.diagonal (fun i => (d i : ℂ)) * star V) * V = 0 at t
  rw [← mul_assoc,← mul_assoc,show star V * V = 1 from energyFrame_unitary_left U,
    one_mul,mul_assoc,show star V * V = 1 from energyFrame_unitary_left U,mul_one] at t
  have k := congrArg (fun T : Op n => T i i) t
  simp [d,c,Real.sq_sqrt (energy_eigen_nonnegative U i)] at k

include h in
theorem height_unit {c : ℝ} (hc : c ∈ spectrumRows U) : c ≤ 1 := by
  by_contra! hg
  have neg : 1 - c^2 < 0 := by nlinarith
  apply present hc
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  change act (heightProjection U c) x = 0
  by_contra he
  have e := center_norm h c x
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he)
  have hn := mul_neg_of_neg_of_pos neg hp
  have hl := mul_nonneg ((sq_nonneg _).trans (cost_lower h.2.1 h.2.2 c))
    (sq_nonneg ‖act (star (center U m)) (act (heightProjection U c) x)‖)
  exact not_lt_of_ge (hl.trans_eq e) hn

include h in
theorem radius_original {c : ℝ} (hc : c ∈ spectrumRows U) : c ≤ radius m c := by
  have t := height_unit h hc
  have a := height_nonneg hc
  apply le_of_sq_le_sq _ ((h.2.1.le).trans (radius_lower h.2.1 h.2.2 c))
  rw [radius_sq h.2.1 h.2.2,cost]
  nlinarith only [mul_nonneg (sq_nonneg m) (show 0 ≤ 1-c^2 from by nlinarith)]

include h in
theorem radius_upper {c : ℝ} (hc : c ∈ spectrumRows U) : radius m c ≤ 1 := by
  have t := height_unit h hc
  have a := height_nonneg hc
  apply le_of_sq_le_sq _ zero_le_one
  rw [radius_sq h.2.1 h.2.2,cost]
  have hm := h.2
  nlinarith only [mul_nonneg (show 0 ≤ 1-m^2 from by nlinarith [hm.1,hm.2])
    (show 0 ≤ 1-c^2 from by nlinarith)]

#print axioms XuGap.SeaRows.present
#print axioms XuGap.SeaRows.height_unit
#print axioms XuGap.SeaRows.radius_original
#print axioms XuGap.SeaRows.radius_upper

end XuGap.SeaRows
