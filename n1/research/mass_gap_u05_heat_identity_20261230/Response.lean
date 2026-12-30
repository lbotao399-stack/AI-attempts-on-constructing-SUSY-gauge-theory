import ThermalWords.Tail
import ThermalWords.SoftKernel

/-! Uniform matrix bounds in spectral norm. There is no cardinality loss in passing from the scalar sign to the operator. -/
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
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra

theorem spec_bound {d : Slot n → ℝ} {r : ℝ} (hr : 0 ≤ r) (hd : ∀ i, |d i| ≤ r) :
    ‖spec h.eigenvectorUnitary.val d‖ ≤ r := by
  let U := h.eigenvectorUnitary.val
  have hU := XuGap.ActualU1MatrixSpectralU01.unitary_norm U h.eigenvectorUnitary.property.1
  have hD : ‖Matrix.diagonal (fun i => (d i:ℂ))‖ ≤ r := by
    apply XuGap.ActualU1MatrixSpectralU01.diagonal_norm_le _ _ hr
    intro i
    simpa using hd i
  unfold spec
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans ?_)
  change ‖U‖ * _ * ‖star U‖ ≤ _
  simpa only [norm_star,hU,one_mul,mul_one] using hD.trans_eq rfl

def switch (h : H.IsHermitian) (u : ℝ) := (2:ℂ) • filling h u - 1

theorem switch_spec (u : ℝ) :
    switch h u = spec h.eigenvectorUnitary.val (fun i => response u (h.eigenvalues i)) := by
  rw [switch,filling,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,← spec_smul,
    ← spec_one _ h.eigenvectorUnitary.property.2,← spec_sub]
  rfl

theorem switch_bound (u : ℝ) : ‖switch h u‖ ≤ 1 := by
  rw [switch_spec]
  exact spec_bound h zero_le_one (fun i => response_bound u _)

theorem chir_norm (n : ℕ) [NeZero n] : ‖chir (n:=n)‖ = 1 := by
  apply XuGap.ActualU1MatrixSpectralU01.unitary_norm
  rw [actual_chir_star,actual_chir_sq]

#print axioms ThermalWords.spec_bound
#print axioms ThermalWords.switch
#print axioms ThermalWords.switch_spec
#print axioms ThermalWords.switch_bound
#print axioms ThermalWords.chir_norm

end ThermalWords
end
