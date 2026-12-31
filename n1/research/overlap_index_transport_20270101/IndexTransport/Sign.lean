import XuGap.OverlapIndex
import XuGap.ActualU1PolaritySpectralU01

/-! Use the original sign series on any finite spin and colour space. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {I : Type} [Fintype I] [DecidableEq I]

def rest (H : Matrix I I ℂ) := 1 - (1/256:ℂ) • H^2

def matrixSign (H : Matrix I I ℂ) :=
  ((1/16:ℂ) • H) * ∑' k : ℕ, (signCoeff k : ℂ) • (rest H)^k

def signIndex (H : Matrix I I ℂ) : ℂ := -(matrixSign H).trace / 2

theorem sign_slot {n : ℕ} (H : Op n) : matrixSign H = polarity H := rfl

theorem index_slot {n : ℕ} (H : Op n) : signIndex H = -(polarity H).trace / 2 := rfl

structure Covered (H : Matrix I I ℂ) : Prop where
  herm : H.IsHermitian
  residual : ‖rest H‖ ≤ 1023/1024
  upper : ‖H‖ ^ 2 ≤ (256:ℝ)

variable {H : Matrix I I ℂ} [Nonempty I]

theorem Covered.bounds (a : Covered H) (i : I) :
    1/4 ≤ (a.herm.eigenvalues i)^2 ∧ (a.herm.eigenvalues i)^2 ≤ 256 := by
  refine ⟨hermitian_gap_from_slack _ a.herm a.residual i,?_⟩
  have e := eigen_abs_le_norm H a.herm i
  nlinarith [a.upper, sq_abs (a.herm.eigenvalues i),abs_nonneg (a.herm.eigenvalues i),norm_nonneg H]

end IndexTransport

#print axioms IndexTransport.sign_slot
#print axioms IndexTransport.index_slot
#print axioms IndexTransport.Covered.bounds
