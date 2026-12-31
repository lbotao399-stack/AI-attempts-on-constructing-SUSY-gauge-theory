import BoundaryWords.Perpendicular
import BoundaryWords.Orthogonal
import ThermalWords.NormalDet

/-! All squared massive operators share the eigenbasis of the squared overlap. Their eigenvalues are affine in mass squared. -/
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

def normalSquare (U : Config n) : Op n := star (overlap U) * overlap U

theorem physical_pair (h : gaugeDensity β U ≠ 0) :
    normalSquare U + star (1-overlap U)*(1-overlap U) = 1 := by
  have q := mass_squares h 1
  rw [mass_split,Complex.ofReal_one,one_smul,show overlap U + (1-overlap U) = 1 by abel,
    star_one,one_mul] at q
  exact q

theorem normalPos (U : Config n) : (normalSquare U).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

def eigenSquare (U : Config n) := (normalPos U).isHermitian.eigenvalues

theorem eigen_window (h : gaugeDensity β U ≠ 0) (j : Slot n) :
    eigenSquare U j ∈ Set.Icc (0:ℝ) 1 := by
  have a := contract_of_pair (physical_pair h)
  refine ⟨(normalPos U).eigenvalues_nonneg j,(le_abs_self _).trans
    ((eigen_abs_le_norm _ (normalPos U).isHermitian j).trans ?_)⟩
  exact (norm_mul_le _ _).trans (by rw [norm_star]; exact mul_le_one₀ a (norm_nonneg _) a)

theorem square_interpolation (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (massive U m) * massive U m =
      normalSquare U + ((m^2:ℝ):ℂ) • (1 - normalSquare U) := by
  have a := (eq_sub_iff_add_eq'.mpr (physical_pair h))
  rw [← mass_squares h m,← a,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [Complex.ofReal_pow,pow_two,Complex.ofReal_mul,show star (m:ℂ) = m from Complex.conj_ofReal m]
  rfl

#print axioms BoundaryWords.normalSquare
#print axioms BoundaryWords.physical_pair
#print axioms BoundaryWords.normalPos
#print axioms BoundaryWords.eigenSquare
#print axioms BoundaryWords.eigen_window
#print axioms BoundaryWords.square_interpolation

end BoundaryWords
end
