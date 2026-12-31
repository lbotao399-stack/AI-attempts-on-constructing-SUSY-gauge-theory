import BoundaryWords.MassSpectrum
import BoundaryWords.OrientedSquare

/-! A real, nonnegative product for the fourth power of the Majorana vacuum, with the sharp zero modes retained. -/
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

def massFactor (x m : ℝ) := x + m^2 * (1-x)

theorem square_matrix (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (massive U m) * massive U m = spec (normalPos U).isHermitian.eigenvectorUnitary.val
      (fun i => massFactor (eigenSquare U i) m) := by
  let a := (normalPos U).isHermitian
  have t : normalSquare U = spec a.eigenvectorUnitary.val (eigenSquare U) :=
    a.spectral_theorem
  rw [square_interpolation h m]
  conv_lhs => rw [t]
  rw [← spec_one _ a.eigenvectorUnitary.property.2,← spec_sub,
    ← spec_smul,← spec_add]
  rfl

theorem fourth (he : Even n) (h : gaugeDensity β U ≠ 0) (p : 0 ≤ m) (b : m ≤ 1) :
    ‖vacuum U m‖^4 = ∏ i, massFactor (eigenSquare U i) m := by
  have q := congrArg Matrix.det (square_matrix h m)
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,
    ← oriented_square he h p b,det_spec,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    norm_pow,← pow_mul] at q
  exact Complex.ofReal_injective q

theorem factor_pos {x : ℝ} (e : x ∈ Set.Icc (0:ℝ) 1) (m : ℝ) :
    0 ≤ massFactor x m := add_nonneg e.1 (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr e.2))

theorem increasing_mass {x : ℝ} (e : x ∈ Set.Icc (0:ℝ) 1) (p : 0 ≤ m) (t : m ≤ u) :
    massFactor x m ≤ massFactor x u :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p t 2) (sub_nonneg.mpr e.2))

#print axioms BoundaryWords.massFactor
#print axioms BoundaryWords.square_matrix
#print axioms BoundaryWords.fourth
#print axioms BoundaryWords.factor_pos
#print axioms BoundaryWords.increasing_mass

end BoundaryWords
end
