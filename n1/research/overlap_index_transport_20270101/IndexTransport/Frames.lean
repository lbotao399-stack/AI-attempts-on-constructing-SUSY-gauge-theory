import IndexTransport.Axial
import IndexTransport.Diagonal

/-! Uniform spectral bounds for all Wilson frames meeting the original commutator test. -/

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

def Small (W : WilsonFrame I) : Prop :=
  ∀ i j : Fin 4, i < j → Switch (W.T i) (W.T j) (1/40)

theorem original_small {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) :
    Small (actualWilsonFrame U) := shift_commutator_admitted β U h

variable [Nonempty I] {W : WilsonFrame I}

theorem frame_bounds (h : Small W) :
    ‖rest W.H‖ ≤ 1023/1024 ∧ ‖W.H‖^2 ≤ (199/4:ℝ) := by
  let E := W.H^2 - 1 - W.gramSum
  have e : ‖E‖ ≤ 3/4 := (W.H_square_error h).trans (by norm_num)
  have a : W.H^2 = 1 + W.gramSum + E := by dsimp [E]; abel
  refine ⟨slack_norm_from_gram _ _ _ W.gramSum_psd W.gramSum_norm e a,?_⟩
  have g := (norm_add_le (1+W.gramSum) E).trans
    (add_le_add (norm_add_le 1 W.gramSum) e)
  rw [norm_one] at g
  have c := Matrix.l2_opNorm_conjTranspose_mul_self W.H
  change ‖star W.H*W.H‖=‖W.H‖*‖W.H‖ at c
  rw [W.H_star, ← pow_two, ← pow_two] at c
  rw [← c,a]
  linarith [W.gramSum_norm]

theorem frame_gap (h : Small W) (i : I) :
    1/4 ≤ (Matrix.IsHermitian.eigenvalues (show W.H.IsHermitian from W.H_star) i)^2 :=
  hermitian_gap_from_slack _ _ (frame_bounds h).1 i

theorem covered (h : Small W) : Covered W.H :=
  ⟨W.H_star,(frame_bounds h).1,(frame_bounds h).2.trans (by norm_num)⟩

end IndexTransport

#print axioms IndexTransport.original_small
#print axioms IndexTransport.frame_bounds
#print axioms IndexTransport.frame_gap
#print axioms IndexTransport.covered
