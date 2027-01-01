import ActualOldNativeCurvatureAdjointCore432
/-! Exact real physical adjoint block: inverse-output relation
and equivalent forward-output relation, retaining all colors. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
open Matrix
noncomputable section
theorem actualOldNativeAdjointForwardColor432(g:SU2)(v w:Fin 3→ℝ)
    (h:∀c:Fin 3,v c=∑k:Fin 3,adjColor g⁻¹ c k*w k)(c:Fin 3):
    w c=∑k:Fin 3,adjColor g c k*v k:=by
  have hv:v=actualOldNativeAdjointReal432 g⁻¹*ᵥw:=funext h
  have he:actualOldNativeAdjointReal432 g*ᵥv=w:=by
    rw [hv,Matrix.mulVec_mulVec,actualOldNativeAdjointRealInv432,actualOldNativeAdjointRealRight432,Matrix.one_mulVec]
  exact (congrFun he c).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointForwardColor432
