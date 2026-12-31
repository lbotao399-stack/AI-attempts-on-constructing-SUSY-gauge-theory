import ThermalWords.PairEquation
import XuGap.ActualU1PolaritySpectralU01
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Diagonalization of the heat transfer in the Hermitian Wilson eigenbasis. -/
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

omit [NeZero n] in
theorem exp_real_vec (d : Slot n → ℝ) :
    NormedSpace.exp ℝ (fun i => (d i:ℂ)) = fun i => (Real.exp (d i):ℂ) := by
  funext i
  have h₁ := NormedSpace.map_exp ℝ (Pi.evalRingHom (fun _ : Slot n => ℂ) i)
    (continuous_apply i) (fun i => (d i:ℂ))
  have h₂ := NormedSpace.map_exp ℝ Complex.ofRealHom Complex.continuous_ofReal (d i)
  rw [Real.exp_eq_exp_ℝ]
  exact h₁.trans h₂.symm

omit [NeZero n] in
theorem exp_spec (d : Slot n → ℝ) :
    NormedSpace.exp ℝ (spec h.eigenvectorUnitary.val d) =
      spec h.eigenvectorUnitary.val (fun i => Real.exp (d i)) := by
  let V := h.eigenvectorUnitary.val
  have l : star V * V = 1 := h.eigenvectorUnitary.property.1
  have p := Matrix.exp_conj ℝ V (Matrix.diagonal (fun i => (d i:ℂ)))
    (Matrix.isUnit_of_left_inverse l)
  rw [Matrix.inv_eq_left_inv l, Matrix.exp_diagonal,exp_real_vec] at p
  exact p

include h in
theorem flow_spec (u : ℝ) :
    flow H u = spec h.eigenvectorUnitary.val (fun i => Real.exp (u * h.eigenvalues i)) := by
  have hs : H = spec h.eigenvectorUnitary.val h.eigenvalues := h.spectral_theorem
  have hs' := (congrArg (fun M : Op n => u • M) hs)
  unfold flow exponential
  dsimp only at hs'
  rw [hs',← Complex.coe_smul,← spec_smul,exp_spec h]
  rfl

include h in
theorem transfer_spec (u : ℝ) :
    transfer H u = spec h.eigenvectorUnitary.val
      (fun i => Real.exp (2 * u * h.eigenvalues i)) := by
  rw [transfer,flow_spec h,spec_mul _ h.eigenvectorUnitary.property.1]
  apply congrArg (spec h.eigenvectorUnitary.val)
  funext i
  change Real.exp _ * Real.exp _ = Real.exp _
  rw [← Real.exp_add]
  ring_nf

#print axioms ThermalWords.exp_real_vec
#print axioms ThermalWords.exp_spec
#print axioms ThermalWords.flow_spec
#print axioms ThermalWords.transfer_spec

end ThermalWords
end
