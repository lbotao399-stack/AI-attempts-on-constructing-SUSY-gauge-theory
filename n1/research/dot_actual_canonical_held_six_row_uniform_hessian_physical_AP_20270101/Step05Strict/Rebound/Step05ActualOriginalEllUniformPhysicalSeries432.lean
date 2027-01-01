import Step05ActualOriginalEllPhysicalSeries432Rebound
import ActualOldUniformEllWeightedCover432

/-! Actual before-L ell weighted supplier rebinding to physical
Taylor row, after coimport-safe physical frame series rebind. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix.Norms.L2Operator

theorem rawTopOriginalLiteralEllCoeffEq432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(z:LiftVector)(a b:HistTwo):
    rawTopOriginalEllCoeff432 steps row z a b=actualOldLiteralEllCoeff432 steps row z a b:=rfl

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopOriginalUniformEllPhysicalSeries432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(B w:ℝ)(hB:0≤B)
    (hBound:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (hu:2* |w| *B≤actualOldHistUniformContourWidth432 J κmin row/4):
    rawTopOriginalActualEllValue432 N steps row A e w=
      ∑' k:ℕ,w^k*rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e k:=by
  apply rawTopOriginalEllPhysicalSeries432 N steps row A e B _ w hB hBound hu
  intro q
  have h:= (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow e.2.1 q).2.1
  simpa [rawTopOriginalLiteralEllCoeffEq432,canonicalRoute_length,actualOrdinaryEllCoverLength432,mul_comm] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalLiteralEllCoeffEq432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalUniformEllPhysicalSeries432
