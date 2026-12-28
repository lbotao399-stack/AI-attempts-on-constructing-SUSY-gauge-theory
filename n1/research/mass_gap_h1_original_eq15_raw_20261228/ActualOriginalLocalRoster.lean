import XuGap.ActualOriginalLocalLinearWard
import XuGap.ActualCenteredOriginalProduct
import XuGap.SpinSymbol
noncomputable section
open Set Metric
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {T : JointSpectrum H} (X : ContinuumSector T L ι)
variable (F G : Module.End ℂ T.resolution.smooth) (p : Bool) (r : ℝ) (hr : 0<r) (c : ℂ)

/-- Same literal source and both actual Ward variations on all physical translates;
the linear row contains only actual compact smears of declared parity. -/
structure ActualOriginalLocalRoster : Prop where
  fields : ∀ x:Momentum,
    T.shiftCore x F∈actualLocalLinearRow X.fields (closedBall x (4*r)) p ∧
    T.shiftCore x G∈actualLocalLinearRow X.fields (closedBall x (4*r)) p
  spin : ∀ x:Momentum,∀ z:ℂ,
    gradedDiff (X.fields.susy.spin z) (T.shiftCore x F) p∈actualLocalLinearRow X.fields (closedBall x (4*r)) (!p) ∧
    gradedDiff (X.fields.susy.spin z) (T.shiftCore x G) p∈actualLocalLinearRow X.fields (closedBall x (4*r)) (!p)
  translation : ∀ x:Momentum,∀ z:ℂ,
    oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (T.shiftCore x F)∈
      actualLocalLinearRow X.fields (closedBall x (4*r)) p ∧
    oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (T.shiftCore x G)∈
      actualLocalLinearRow X.fields (closedBall x (4*r)) p

include hr in
theorem actualOriginalLocalRoster_product (hRoster : ActualOriginalLocalRoster X F G p r)
    (z : ℂ) (x : Momentum) (y w : Spatial) (hy : 24<‖w-y‖) :
    Commute (oddDiff (X.fields.susy.spin z) (T.shiftCore (r • (x+spaceVector y)) (F*G-c • 1)))
      (T.shiftCore (r • (x+spaceVector w)) (F*G-c • 1)) ∧
    Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z))
      (T.shiftCore (r • (x+spaceVector y)) (F*G-c • 1)))
      (T.shiftCore (r • (x+spaceVector w)) (F*G-c • 1)) := by
  let a:=r • (x+spaceVector y)
  let b:=r • (x+spaceVector w)
  have h := apart_translates hr x hy
  rw [actualShiftCore_centeredProduct T,actualShiftCore_centeredProduct T]
  have hF : T.shiftCore a F∈actualLocalLinearRow X.fields (closedBall a (4*r)) p := (hRoster.fields a).1
  have hG : T.shiftCore a G∈actualLocalLinearRow X.fields (closedBall a (4*r)) p := (hRoster.fields a).2
  have hU : T.shiftCore b F∈actualLocalLinearRow X.fields (closedBall b (4*r)) p := (hRoster.fields b).1
  have hV : T.shiftCore b G∈actualLocalLinearRow X.fields (closedBall b (4*r)) p := (hRoster.fields b).2
  constructor
  · apply actualLocalLinear_centeredWard X.fields h p true _ _ _ _ _ c c hF hG hU hV
    · cases p <;> exact (hRoster.spin a z).1
    · cases p <;> exact (hRoster.spin a z).2
  · apply actualLocalLinear_centeredWard X.fields h p false _ _ _ _ _ c c hF hG hU hV
    · cases p <;> exact (hRoster.translation a z).1
    · cases p <;> exact (hRoster.translation a z).2

#print axioms XuGap.actualOriginalLocalRoster_product
end XuGap