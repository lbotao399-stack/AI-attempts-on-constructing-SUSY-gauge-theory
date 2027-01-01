import BareBound.Sections
import XuGap.ActualU2SpinReality

/-! The literal totalized matrix is bounded on every configuration. The admitted branch is identified separately and does not use the nonsummable fallback. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2SpinReality
open ActualU1AdmittedPolarityU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (m : ℝ) (U : Config n)

theorem op_one {X : Op n} (e : star X * X = 1) : ‖X‖ = 1 := by
  have h := congrArg norm e
  rw [CStarRing.norm_star_mul_self,norm_one] at h
  nlinarith [norm_nonneg X]

theorem norm_chir : ‖(chir : Op n)‖ = 1 :=
  op_one (by rw [actual_chir_star,actual_chir_sq])

omit [NeZero n] in
theorem star_J : star (J (n:=n)) = -J := by
  have h : star spinJ = -spinJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinJ]
  unfold J
  rw [liftSpin_star,h,liftSpin_neg]

theorem norm_J : ‖(J : Op n)‖ = 1 := by
  apply op_one
  rw [star_J,neg_mul,J_square,neg_neg]

theorem unitary_on_support (β : ℝ) (h : gaugeDensity β U ≠ 0) :
    star (polarity (wilsonH U)) * polarity (wilsonH U) = 1 := by
  rw [self_adjoint _ (actual_wilson_hermitian U)]
  exact involution _ (actual_series_summable β U h)

theorem dirac : ‖massive U m‖ ≤ max 1 |m| := by
  apply sharp
  refine (norm_mul_le _ _).trans ?_
  rw [norm_chir,one_mul]
  exact norm_le _ (actual_wilson_hermitian U)

theorem majorana : ‖majoranaMatrix U m‖ ≤ max 1 |m| := by
  rw [majoranaMatrix,charge_eq]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_neg,norm_J,norm_chir,one_mul,one_mul]
  exact dirac _ _

end
end XuGap.BareBound
#print axioms XuGap.BareBound.op_one
#print axioms XuGap.BareBound.norm_chir
#print axioms XuGap.BareBound.star_J
#print axioms XuGap.BareBound.norm_J
#print axioms XuGap.BareBound.unitary_on_support
#print axioms XuGap.BareBound.dirac
#print axioms XuGap.BareBound.majorana
