import BoundaryWords.MassTrace

/-! The trace of the massive overlap resolvent counts softened zero modes with all multiplicities. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder

theorem inverse_square (h : gaugeDensity β U ≠ 0) (p : 0 < m) :
    (star (massive U m)*massive U m)⁻¹ =
      spec (normalPos U).isHermitian.eigenvectorUnitary.val
        (fun i => (massFactor (eigenSquare U i) m)⁻¹) := by
  let a := (normalPos U).isHermitian
  apply Matrix.inv_eq_right_inv
  rw [square_matrix h,spec_mul _ a.eigenvectorUnitary.property.1]
  refine Eq.trans (congrArg (spec a.eigenvectorUnitary.val) ?_)
    (spec_one _ a.eigenvectorUnitary.property.2)
  funext i
  exact mul_inv_cancel₀ (factor_strict p (eigen_window h i)).ne'

theorem mass_spectrum (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    massReading m U = ∑ i, occupied m (eigenSquare U i) := by
  let a := (normalPos U).isHermitian
  have f : ((m^2:ℝ):ℂ) • (1-normalSquare U) =
      spec a.eigenvectorUnitary.val (fun i => m^2 * (1 - eigenSquare U i)) := by
    have t : normalSquare U = spec a.eigenvectorUnitary.val (eigenSquare U) :=
      a.spectral_theorem
    conv_lhs => rw [t]
    rw [← spec_one _ a.eigenvectorUnitary.property.2,← spec_sub,← spec_smul]
    rfl
  rw [mass_gram h p b,f,inverse_square h p,spec_mul _ a.eigenvectorUnitary.property.1,
    trace_spec,Complex.ofReal_re]
  simp only [Pi.mul_apply,occupied,div_eq_mul_inv]

#print axioms BoundaryWords.inverse_square
#print axioms BoundaryWords.mass_spectrum

end BoundaryWords
end
