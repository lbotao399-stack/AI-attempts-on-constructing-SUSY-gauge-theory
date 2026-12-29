import XuGap.OriginalShortTagSliceBijection851
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
namespace XuGap.NativeSchwartz
noncomputable section
variable {S R B:Type}{rt:S→R}{root:R→S}{src dst:B→S}
theorem originalShortTagPathAdd851 (path:S→List B)(u v:B→ℝ)(s:S):
    originalShortTagPath851 path (u+v) s=
      originalShortTagPath851 path u s+originalShortTagPath851 path v s:=by
  unfold originalShortTagPath851
  induction path s with
  | nil=>simp
  | cons b L ih=>simp only [List.map_cons,List.sum_cons,ih,Pi.add_apply];ring
theorem originalShortTagPathSmul851 (path:S→List B)(c:ℝ)(u:B→ℝ)(s:S):
    originalShortTagPath851 path (c•u) s=c*originalShortTagPath851 path u s:=by
  unfold originalShortTagPath851
  induction path s with
  | nil=>simp
  | cons b L ih=>simp only [List.map_cons,List.sum_cons,ih,Pi.smul_apply,smul_eq_mul];ring
def OriginalShortTagForest851.submodule (T:OriginalShortTagForest851 S R B rt root src dst):Submodule ℝ (B→ℝ) where
  carrier:={u|T.slice u}
  zero_mem':=by intro x y h; rfl
  add_mem':=by intro u v hu hv x y h; change u (T.bond x y)+v (T.bond x y)=0;rw [hu x y h,hv x y h];simp
  smul_mem':=by intro c u hu x y h; change c*u (T.bond x y)=0;rw [hu x y h];simp
/-- The actual path-slice coordinate change is linear, hence constant
Jacobian after the actual finite slice charts. Exact inverse is the
same opposite rooted path move, not a fitted determinant. -/
def originalShortTagForestLinearEquiv851
    (T U:OriginalShortTagForest851 S R B rt root src dst):
    T.submodule≃ₗ[ℝ]U.submodule where
  toFun u:=⟨U.move u.1,originalShortTagForestMoveSlice851 U u.1⟩
  invFun u:=⟨T.move u.1,originalShortTagForestMoveSlice851 T u.1⟩
  left_inv u:=Subtype.ext (originalShortTagForestInverse851 T U u.1 u.2)
  right_inv u:=Subtype.ext (originalShortTagForestInverse851 U T u.1 u.2)
  map_add' u v:=by
    apply Subtype.ext
    funext b
    change U.move (u.1+v.1) b=U.move u.1 b+U.move v.1 b
    simp only [OriginalShortTagForest851.move,originalShortTagGradient851,originalShortTagPathAdd851,Pi.add_apply]
    ring
  map_smul' c u:=by
    apply Subtype.ext
    funext b
    change U.move (c•u.1) b=c*U.move u.1 b
    simp only [OriginalShortTagForest851.move,originalShortTagGradient851,originalShortTagPathSmul851,Pi.smul_apply,smul_eq_mul]
    ring
#print axioms originalShortTagForestLinearEquiv851
end
end XuGap.NativeSchwartz
