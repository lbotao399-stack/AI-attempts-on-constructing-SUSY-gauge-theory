import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-! Finite actual paired quaternionic determinant phase lemma.
For the original old rectangular compression choose the
original paired oriented basis in source and target; both
antiunitary coefficient matrices are the same paired J.
This is only the algebraic determinant reality / local
positive-germ receiver; original physical A,J and flat
positive magnitude are separate actual source receipts. -/
namespace Step17Source.Occupied.Marked
open Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldPairedQuaternionicDetReal432
    (A J:Matrix I I ℂ)(hJ:J.det≠0)
    (hA:A*J=J*(A.map star)):
    star A.det=A.det:=by
  have h:=congrArg Matrix.det hA
  rw [Matrix.det_mul,Matrix.det_mul] at h
  have hmap : (A.map star).det = star A.det := by
    change (A.map (starRingEnd ℂ)).det = (starRingEnd ℂ) A.det
    exact ((starRingEnd ℂ).map_det A).symm
  rw [hmap] at h
  have he:J.det*A.det=J.det*star A.det:=by simpa [mul_comm] using h
  exact (mul_left_cancel₀ hJ he).symm

theorem actualOldPairedQuaternionicDetImZero432
    (A J:Matrix I I ℂ)(hJ:J.det≠0)(hA:A*J=J*(A.map star)):
    A.det.im=0:=by
  have h:=congrArg Complex.im (actualOldPairedQuaternionicDetReal432 A J hJ hA)
  have he:-A.det.im=A.det.im:=by simpa using h
  linarith

theorem actualOldPairedQuaternionicDetPositiveGerm432
    (A J:Matrix I I ℂ)(hJ:J.det≠0)(hA:A*J=J*(A.map star))
    (lam0:ℝ)(hlam:0<lam0)(hnear:‖A.det-(lam0:ℂ)‖<lam0):
    0<A.det.re ∧ A.det=(A.det.re:ℂ):=by
  have him:=actualOldPairedQuaternionicDetImZero432 A J hJ hA
  have hreal:A.det=(A.det.re:ℂ):=by
    apply Complex.ext <;> simp [him]
  have hr:|A.det.re-lam0|<lam0:=by
    rw [hreal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hnear
    exact hnear
  exact ⟨by linarith [(abs_lt.mp hr).1],hreal⟩

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldPairedQuaternionicDetPositiveGerm432
