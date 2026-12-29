import XuGap.ActualCommonGraphAlgebra
import XuGap.ActualCommonGraphWeakLimit
import XuGap.ActualCommonGraphExactAbelian
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
def actualCommonCenterStarAlgebra : StarSubalgebra ℂ (H→L[ℂ]H) where
  carrier:={X|GraphComm S.resolution.dense (F.fields univ) X}
  mul_mem' := fun hX hY=>actualCommonGraph_mul _ _ hX hY
  one_mem' := actualCommonGraph_one
  add_mem' := fun hX hY=>actualCommonGraph_add _ _ hX hY
  zero_mem' := by
    have h:=actualCommonGraph_smul (F:=F) 0 (1:H→L[ℂ]H) actualCommonGraph_one
    simpa using h
  algebraMap_mem' := fun c=>by
    have h:=actualCommonGraph_smul (F:=F) c (1:H→L[ℂ]H) actualCommonGraph_one
    simpa only [Algebra.algebraMap_eq_smul_one] using h
  star_mem' := fun h=>by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact actualCommonGraph_adjoint _ h

theorem actualCommonCenterStarAlgebra_closed:
    IsClosed (actualCommonCenterStarAlgebra F:Set (H→L[ℂ]H)):=by
  apply isSeqClosed_iff_isClosed.mp
  intro X Y hX hlim
  have hh (u v:H):Tendsto (fun n=>⟪u,X n v⟫_ℂ) atTop (𝓝 ⟪u,Y v⟫_ℂ):=by
    have hc:Continuous (fun A:H→L[ℂ]H=>⟪u,A v⟫_ℂ):=by fun_prop
    exact hc.continuousAt.tendsto.comp hlim
  exact actualCommonGraph_weakLimit X Y hh hX
variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
include hDense hGround hTrans in
theorem actualCommonCenterStarAlgebra_mulComm (X Y:actualCommonCenterStarAlgebra F):X*Y=Y*X:=by
  apply Subtype.ext
  exact (actualCommonGraph_exactAbelian F hDense hGround hTrans X Y X.property Y.property).eq
#print axioms XuGap.actualCommonCenterStarAlgebra
#print axioms XuGap.actualCommonCenterStarAlgebra_closed
#print axioms XuGap.actualCommonCenterStarAlgebra_mulComm
end XuGap
