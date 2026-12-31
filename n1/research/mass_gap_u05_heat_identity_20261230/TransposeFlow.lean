import ThermalWords.Filling

/-! Charge intertwines the transpose of the heat transfer with the heat transfer. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {H : Op n} (h : H.IsHermitian)
open XuGap.ActualU2SpinReality

theorem heat_bilinear (e : Hᵀ * J = J * H) (u : ℝ) :
    (flow H u)ᵀ * J = J * flow H u := by
  have l : -(J (n:=n)) * J = 1 := by rw [neg_mul,J_square,neg_neg]
  have r : J (n:=n) * -J = 1 := by rw [mul_neg,J_square,neg_neg]
  have t : (u • H)ᵀ = J * (u • H) * -J := by
    rw [Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,← e,mul_assoc,r,mul_one]
  unfold flow exponential
  rw [← Matrix.exp_transpose,t]
  have p := Matrix.exp_conj ℝ J (u • H) (Matrix.isUnit_of_left_inverse l)
  rw [Matrix.inv_eq_left_inv l] at p
  rw [p,mul_assoc _ (-J),l,mul_one]

theorem transfer_bilinear (e : Hᵀ * J = J * H) (u : ℝ) :
    (transfer H u)ᵀ * J = J * transfer H u := by
  rw [transfer,Matrix.transpose_mul,mul_assoc,heat_bilinear e,← mul_assoc,heat_bilinear e,
    mul_assoc]

theorem solves_other (u : ℝ) : (transfer H u + 1) * filling h u = transfer H u := by
  have p := filling_solves h u
  rw [Logistic,filling,transfer_spec h,← spec_one _ h.eigenvectorUnitary.property.2,
    ← spec_add,spec_mul _ h.eigenvectorUnitary.property.1] at p
  rw [filling,transfer_spec h,← spec_one _ h.eigenvectorUnitary.property.2,
    ← spec_add,spec_mul _ h.eigenvectorUnitary.property.1,mul_comm]
  exact p

include h in
theorem solves_invertible (u : ℝ) : (transfer H u + 1) * (1 - filling h u) = 1 := by
  rw [mul_sub,mul_one,solves_other,add_sub_cancel_left]

#print axioms ThermalWords.heat_bilinear
#print axioms ThermalWords.transfer_bilinear
#print axioms ThermalWords.solves_other
#print axioms ThermalWords.solves_invertible

end ThermalWords
end
