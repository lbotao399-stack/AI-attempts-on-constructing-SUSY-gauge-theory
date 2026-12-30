import ThermalWords.DiagonalHeat
import ThermalWords.Polarization

/-! The occupation ratio, its defining equation and its trace against the Wilson matrix. -/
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

def share (u x : ℝ) := Real.exp (2*u*x) / (Real.exp (2*u*x)+1)

def filling (u : ℝ) : Op n :=
  spec h.eigenvectorUnitary.val (fun i => share u (h.eigenvalues i))

theorem filling_solves (u : ℝ) : Logistic H u (filling h u) := by
  let V := h.eigenvectorUnitary.val
  have l : star V * V = 1 := h.eigenvectorUnitary.property.1
  have r : V * star V = 1 := h.eigenvectorUnitary.property.2
  rw [Logistic,filling,transfer_spec h,← spec_one _ r,← spec_add,spec_mul _ l]
  apply congrArg (spec V)
  funext i
  exact div_mul_cancel₀ _ (show Real.exp (2*u*h.eigenvalues i) + 1 ≠ 0 by positivity)

omit [NeZero n] in
theorem trace_spec (d : Slot n → ℝ) : (spec h.eigenvectorUnitary.val d).trace =
    ((∑ i, d i : ℝ) : ℂ) := by
  unfold spec
  rw [Matrix.trace_mul_comm,← mul_assoc,h.eigenvectorUnitary.property.1,one_mul,
    Matrix.trace_diagonal,Complex.ofReal_sum]

theorem trace_filling (u : ℝ) : (H * filling h u).trace =
    ((∑ i, h.eigenvalues i * share u (h.eigenvalues i) : ℝ):ℂ) := by
  have hs : H = spec h.eigenvectorUnitary.val h.eigenvalues := h.spectral_theorem
  change (H * spec h.eigenvectorUnitary.val _).trace = _
  conv_lhs => arg 1; lhs; rw [hs]
  rw [spec_mul _ h.eigenvectorUnitary.property.1,trace_spec h]
  rfl

#print axioms ThermalWords.share
#print axioms ThermalWords.filling
#print axioms ThermalWords.filling_solves
#print axioms ThermalWords.trace_spec
#print axioms ThermalWords.trace_filling

end ThermalWords
end
