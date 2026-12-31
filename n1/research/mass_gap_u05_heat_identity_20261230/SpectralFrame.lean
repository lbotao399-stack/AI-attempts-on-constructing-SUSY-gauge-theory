import ThermalWords.Extensive
import ThermalWords.CircleRoot

/-! Lift the real cosine recurrence to the Wilson operator. The coefficient matrix at frequency k has degree at most 2k in H. -/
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
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01
open XuGap.ActualU1SourceWellDefinedU01
variable {H : Op n} (h : H.IsHermitian)

def reduced (H : Op n) : Op n :=
  ((1/28:ℝ):ℂ) • (((113/4:ℝ):ℂ) • (1 : Op n) - H^2)

def harmonic (H : Op n) : ℕ → Op n
  | 0 => 1
  | 1 => reduced H
  | k+2 => ((2:ℝ):ℂ) • (reduced H * harmonic H (k+1)) - harmonic H k

theorem reduced_spec :
    reduced H = spec h.eigenvectorUnitary.val (fun i => coordinate (h.eigenvalues i)) := by
  have a : H = spec h.eigenvectorUnitary.val h.eigenvalues := h.spectral_theorem
  rw [reduced]
  conv_lhs => rw [a]
  rw [spec_pow _ h.eigenvectorUnitary.property.1 h.eigenvectorUnitary.property.2,
    ← spec_one _ h.eigenvectorUnitary.property.2,← spec_smul,← spec_sub,← spec_smul]
  apply congrArg (spec _)
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.one_apply,Pi.pow_apply,smul_eq_mul,coordinate]
  ring

theorem harmonic_spec : ∀ k,
    harmonic H k = spec h.eigenvectorUnitary.val
      (fun i => mode (coordinate (h.eigenvalues i)) k)
  | 0 => by simp only [harmonic,mode]; exact (spec_one _ h.eigenvectorUnitary.property.2).symm
  | 1 => by simp only [harmonic,mode]; exact reduced_spec h
  | k+2 => by
    rw [harmonic,reduced_spec h,harmonic_spec (k+1),harmonic_spec k,
      spec_mul _ h.eigenvectorUnitary.property.1,← spec_smul,← spec_sub]
    apply congrArg (spec _)
    funext i
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,mode,mul_assoc]

#print axioms ThermalWords.reduced
#print axioms ThermalWords.harmonic
#print axioms ThermalWords.reduced_spec
#print axioms ThermalWords.harmonic_spec

end ThermalWords
end
