import XuGap.OriginalShortTagSliceLinear851
import XuGap.OriginalShortTagFixedIntegral851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {S R B i:Type} {rt:S→R}{root:R→S}{src dst:B→S}
 [Fintype B][Fintype i][DecidableEq i][DecidableEq B]
/-- Literal complete forest chart coordinates, preserving the exact
physical embedding and actual root-zero path correction. -/
def originalShortTagChartMatrix851
    (T:OriginalShortTagForest851 S R B rt root src dst)
    (E:(i→ℝ)≃ₗ[ℝ]T.submodule):Matrix B i ℝ:=
  LinearMap.toMatrix' (T.submodule.subtype.comp E.toLinearMap)
omit [Fintype B] [DecidableEq B] in
theorem originalShortTagChartRead851
    (T:OriginalShortTagForest851 S R B rt root src dst)
    (E:(i→ℝ)≃ₗ[ℝ]T.submodule)(x:i→ℝ):
    (originalShortTagChartMatrix851 T E).mulVec x=(E x).1:=by
  rw [←Matrix.toLin'_apply,originalShortTagChartMatrix851,Matrix.toLin'_toMatrix']
  rfl
/-- Construct the SAME chart change from the two actual tree coordinate
equivalences and literal forest move. No independently selected M. -/
def originalShortTagChartChange851
    (T U:OriginalShortTagForest851 S R B rt root src dst)
    (E:(i→ℝ)≃ₗ[ℝ]T.submodule)(F:(i→ℝ)≃ₗ[ℝ]U.submodule):(i→ℝ)≃ₗ[ℝ](i→ℝ):=
  (E.trans (originalShortTagForestLinearEquiv851 T U)).trans F.symm
omit [Fintype B] [DecidableEq B] in
theorem originalShortTagChartChangeRead851
    (T U:OriginalShortTagForest851 S R B rt root src dst)
    (E:(i→ℝ)≃ₗ[ℝ]T.submodule)(F:(i→ℝ)≃ₗ[ℝ]U.submodule)(x:i→ℝ):
    let M:=LinearMap.toMatrix' (originalShortTagChartChange851 T U E F).toLinearMap
    (originalShortTagChartMatrix851 U F).mulVec (M.mulVec x)=U.move (E x).1:=by
  dsimp only
  rw [originalShortTagChartRead851,←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  change (F (F.symm (originalShortTagForestLinearEquiv851 T U (E x)))).1=_
  rw [LinearEquiv.apply_symm_apply]
  rfl
omit [Fintype B] [DecidableEq B] in
theorem originalShortTagChartChangeDet851
    (T U:OriginalShortTagForest851 S R B rt root src dst)
    (E:(i→ℝ)≃ₗ[ℝ]T.submodule)(F:(i→ℝ)≃ₗ[ℝ]U.submodule):
    (LinearMap.toMatrix' (originalShortTagChartChange851 T U E F).toLinearMap).det≠0:=by
  let C:=originalShortTagChartChange851 T U E F
  let M:=LinearMap.toMatrix' C.toLinearMap
  let N:=LinearMap.toMatrix' C.symm.toLinearMap
  have hMN:M*N=1:=by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    dsimp [M,N]
    rw [Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    ext x
    simp
  exact Matrix.det_ne_zero_of_right_inverse hMN
#print axioms originalShortTagChartRead851
#print axioms originalShortTagChartChangeRead851
#print axioms originalShortTagChartChangeDet851
end
end XuGap.NativeSchwartz
