import ThermalWords.NormalDet
import ThermalWords.Sharp
import ThermalWords.TransposeFlow
import XuGap.ActualU1SourceWellDefinedU01

/-! Continuity uses a positive determinant and a single matrix inverse, without choosing eigenvectors continuously. -/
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
open XuGap.ActualU1SourceWellDefinedU01

def scalar (U : Config n) (u : ℝ) := partition (actual_wilson_hermitian U) u

theorem scalar_pos (U : Config n) (u : ℝ) : 0 < scalar U u := partition_pos _ _

theorem transfer_continuous (n : ℕ) [NeZero n] (u : ℝ) :
    Continuous fun U : Config n => transfer (wilsonH U) u := by
  have g : Continuous fun U : Config n => flow (wilsonH U) u :=
    (show Continuous (NormedSpace.exp ℝ : Op n → Op n) from
      NormedSpace.exp_continuous).comp ((continuous_const (y := u)).smul wilsonH_continuous)
  exact g.mul g

theorem scalar_continuous (n : ℕ) [NeZero n] (u : ℝ) :
    Continuous fun U : Config n => scalar U u := by
  simp only [scalar,partition_sqrt]
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((transfer_continuous n u).add continuous_const).matrix_det)

theorem filling_inverse {H : Op n} (h : H.IsHermitian) (u : ℝ) :
    filling h u = 1 - (transfer H u + 1)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (solves_invertible h u),sub_sub_cancel]

theorem filling_continuous (n : ℕ) [NeZero n] (u : ℝ) :
    Continuous fun U : Config n => filling (actual_wilson_hermitian U) u := by
  simp only [filling_inverse]
  apply continuous_const.sub
  rw [continuous_iff_continuousAt]
  intro U
  have p : (transfer (wilsonH U) u + 1).det ≠ 0 := by
    rw [partition_det (actual_wilson_hermitian U)]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (partition_pos _ _).ne')
  have q := continuousAt_matrix_inv (transfer (wilsonH U) u + 1)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ p)
  have g : Continuous fun V : Config n => transfer (wilsonH V) u + 1 :=
    (transfer_continuous n u).add continuous_const
  exact q.comp (f := fun V : Config n => transfer (wilsonH V) u + 1) g.continuousAt

theorem smooth_continuous (n : ℕ) [NeZero n] (u : ℝ) :
    Continuous fun U : Config n => smooth U u :=
  continuous_const.smul (continuous_const.add (continuous_const.mul
    ((continuous_const.smul (filling_continuous n u)).sub continuous_const)))

#print axioms ThermalWords.scalar
#print axioms ThermalWords.scalar_pos
#print axioms ThermalWords.transfer_continuous
#print axioms ThermalWords.scalar_continuous
#print axioms ThermalWords.filling_inverse
#print axioms ThermalWords.filling_continuous
#print axioms ThermalWords.smooth_continuous

end ThermalWords
end
