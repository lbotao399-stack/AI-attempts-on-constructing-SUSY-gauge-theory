import ThermalWords.TraceCut

/-! The finite recurrence yields an operator-norm polynomial approximation to the absolute Wilson Hamiltonian on the actual support. -/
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

def polynomialAbs (d : ℕ) (H : Op n) : Op n :=
  (4:ℝ) • (∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
    (weightMode i * weightMode j) • harmonic H (Nat.dist i j))

theorem polynomial_spec (d : ℕ) :
    polynomialAbs d H = spec h.eigenvectorUnitary.val
      (fun i => scalarCut d (coordinate (h.eigenvalues i))) := by
  let R (k : ℕ) := fun i => mode (coordinate (h.eigenvalues i)) k
  let L := specLinear h.eigenvectorUnitary.val
  have a (k : ℕ) : harmonic H k = L (R k) := harmonic_spec h k
  simp only [polynomialAbs,a,← map_smul,← map_sum]
  apply congrArg L
  funext i
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,R,scalarCut]

theorem absolute_spec (s : gaugeDensity β U ≠ 0) :
    wilsonH U * polarity (wilsonH U) =
      spec (actual_wilson_hermitian U).eigenvectorUnitary.val
        (fun i => |(actual_wilson_hermitian U).eigenvalues i|) := by
  let e := actual_wilson_hermitian U
  have hs : wilsonH U = spec e.eigenvectorUnitary.val e.eigenvalues := e.spectral_theorem
  rw [actual_polarity_is_spectral_sign β U s]
  conv_lhs => lhs; rw [hs]
  rw [spec_mul _ e.eigenvectorUnitary.property.1]
  apply congrArg (spec _)
  funext i
  simp only [Pi.mul_apply,e]
  split
  · rename_i he; rw [mul_one,abs_of_pos he]
  · rename_i he; rw [mul_neg_one,abs_of_nonpos (le_of_not_gt he)]

theorem polynomial_bound (s : gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖polynomialAbs d (wilsonH U) - wilsonH U * polarity (wilsonH U)‖ ≤ 4 * radius^(d+1) := by
  rw [polynomial_spec (actual_wilson_hermitian U),absolute_spec s,← spec_sub]
  exact spec_bound _ (by unfold radius; positivity)
    (fun i => scalar_error (admitted_gap s i) (upper_squared s i) d)

#print axioms ThermalWords.polynomialAbs
#print axioms ThermalWords.polynomial_spec
#print axioms ThermalWords.absolute_spec
#print axioms ThermalWords.polynomial_bound

end ThermalWords
end
