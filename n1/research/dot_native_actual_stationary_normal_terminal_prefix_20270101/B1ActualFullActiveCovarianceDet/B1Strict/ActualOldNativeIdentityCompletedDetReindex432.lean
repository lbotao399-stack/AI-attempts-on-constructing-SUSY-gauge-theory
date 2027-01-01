import ActualOldNativeGaussianIdentityCompletedDet432
/-! Exact generic determinant under an explicit equivalence to the
active block, avoiding any determinant-level physical defeq. -/
namespace Step17Source.Occupied.Marked
open Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeIdentityCompletedDetReindex432 (C:Matrix G G ℝ)(p:G→Prop)
    [DecidablePred p](e:I≃{x:G//p x})(h:∀x,¬p x→∀y,C x y=(1:Matrix G G ℝ) x y)
    (D:Matrix I I ℝ)(hd:∀i j,D i j=C (e i).val (e j).val):
    C.det=D.det:=by
  let B:=C.toSquareBlockProp p
  have hB:C.det=B.det:=actualOldNativeIdentityCompletedDet432 C p h
  have he:D=B.submatrix e e:=by
    ext i j
    rw [hd]
    rfl
  calc
    C.det=B.det:=hB
    _=(B.submatrix e e).det:=(Matrix.det_submatrix_equiv_self e B).symm
    _=D.det:=congrArg Matrix.det he.symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeIdentityCompletedDetReindex432
