import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Real.Basic
/-! Exact determinant of a finite identity-completed active block. -/
namespace Step17Source.Occupied.Marked
open Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeIdentityCompletedDet432(M:Matrix G G ℝ)(p:G→Prop)
    [DecidablePred p](h:∀x,¬p x→∀y,M x y=(1:Matrix G G ℝ) x y):
    M.det=(M.toSquareBlockProp p).det:=by
  have hz(x:G)(hx:¬p x)(y:G)(hy:p y):M x y=0:=by
    rw [h x hx y,Matrix.one_apply,if_neg]
    exact fun he=>hx (by simpa [he] using hy)
  have hI:M.toSquareBlockProp (fun x=>¬p x)=1:=by
    ext x y
    rw [Matrix.toSquareBlockProp_def,Matrix.of_apply,h x.val x.property y.val]
    by_cases he:x=y
    · subst y
      simp [Matrix.one_apply]
    · have hn:(x:G)≠(y:G):=fun hxy=>he (Subtype.ext hxy)
      simp [Matrix.one_apply,he,hn]
  rw [Matrix.twoBlockTriangular_det M p hz,hI,Matrix.det_one,mul_one]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeIdentityCompletedDet432
