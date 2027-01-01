import TargetCenteredSusceptibility.Second
import Paper.Supervariation
import Paper.Identities

/-! Expansion of the affine Gaussian before gauge integration. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeJets
open Paper DoubledMassTarget Matrix MeasureTheory Polynomial
open scoped BigOperators
noncomputable section
variable {N : ℕ+}

theorem quad_eq_form (A : FieldOp N) : quad A = Paper.form A := rfl

theorem quad_smul (t : ℂ) (A : FieldOp N) : quad (t • A) = t • quad A := by
  unfold quad
  simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  simp only [smul_smul]
  congr 1
  funext p
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun z : ℂ => z • (gluino p * gluino q))
  ring

/-- The spin matrix is diagonal in colour and site. -/
theorem raw_mark_eq (N : ℕ+) :
    quad (onSpin (N:=N) chargeConj) = bareAddMark N := by
  unfold quad bareAddMark localRawMass
  rw [← Finset.smul_sum]
  congr 1
  simp only [Component,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [onSpin, Matrix.one_apply, ite_smul, mul_ite, Finset.sum_ite_eq]

/-- Apply the finite exponential addition formula for central nilpotents. -/
theorem affine_gaussian (A B : FieldOp N) (t : ℂ) :
    gaussian (A+t • B) =
      gaussian A * (∑ j ∈ Finset.range (Fintype.card (Component N)+1),
        (t^j/(j.factorial:ℂ)) • (quad B)^j) := by
  change grassExp (Paper.form (A+t • B)) = _
  rw [form_add, exp_add (form_even _) (form_even _) (form_body _) (form_body _)]
  congr 1
  change grassExp (quad (t • B)) = _
  rw [quad_smul]
  unfold grassExp
  apply Finset.sum_congr rfl
  intro j _
  rw [_root_.smul_pow,smul_smul]
  congr 1
  ring

/-- Coefficients before gauge integration. -/
def pointPoly (A B : FieldOp N) : ℂ[X] :=
  ∑ j ∈ Finset.range (Fintype.card (Component N)+1),
    C (berezin (gaussian A * (quad B)^j)/(j.factorial:ℂ)) * X^j

theorem point_eval (A B : FieldOp N) (t : ℂ) :
    (pointPoly A B).eval t = berezin (gaussian (A+t • B)) := by
  rw [pointPoly,eval_finsetSum, affine_gaussian,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_smul_comm,map_smul,smul_eq_mul]
  ring

theorem point_coeff (A B : FieldOp N) (j : ℕ)
    (hj : j ≤ Fintype.card (Component N)) :
    (pointPoly A B).coeff j =
      berezin (gaussian A * (quad B)^j)/(j.factorial:ℂ) := by
  rw [pointPoly,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,Nat.lt_succ_of_le hj,ite_true]

end
end DoubledMassNativeJets
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.quad_eq_form
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.quad_smul
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.raw_mark_eq
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.affine_gaussian
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.pointPoly
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.point_eval
#print axioms TargetCenteredSusceptibility.DoubledMassNativeJets.point_coeff
