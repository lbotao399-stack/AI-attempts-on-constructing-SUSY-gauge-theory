import XuGap.ActualWeakTimeTower
import XuGap.ActualAverageIntegration
import XuGap.ActualFieldGraphEffect
import XuGap.ActualAverageGraphStable
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (r : ℝ) (A : H →L[ℂ] H) (f : TimeTest)
theorem actualAverage_chain (hr : 0 < r) :
    ActualWeakTimeChain S (fun k => S.average r A (actualDiffTests r f k)) := by
  intro k u v
  have h := actualEnergy_integration S hr A (actualDiffTests r f k) u v
  change ⟪(u:H)+(actualEnergyGenerator S u:H),S.average r A (actualDiffTests r f k) v⟫_ℂ =
    ⟪(u:H),S.average r A (actualDiffTests r f k) ((v:H)+(actualEnergyGenerator S v:H))+
      S.average r A (actualDiffTests r f (k+1)) v⟫_ℂ
  rw [inner_add_left,map_add,add_assoc,inner_add_right,h]
  rfl

def actualSmoothedOperator (hr : 0 < r) : Module.End ℂ S.resolution.smooth :=
  actualWeakTimeAct S (fun k => S.average r A (actualDiffTests r f k))
    (actualAverage_chain S r A f hr) 0

theorem actualSmoothedOperator_apply (hr : 0 < r) (x : S.resolution.smooth) :
    (actualSmoothedOperator S r A f hr x:H) = S.average r A f x := rfl

theorem actualSmoothedOperator_contraction (hr : 0 < r) :
    SmoothContraction (actualN S) (actualSmoothedOperator S r A f hr) :=
  actualWeakTimeAct_contraction S _ _

theorem actualSmoothedOperator_remote_commute (hr : 0 < r) (F G : Module.End ℂ S.resolution.smooth)
    (h : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ)
    (hf : ∀ t, f t ≠ 0 → (actualFieldGraph S.resolution.smooth F G
      S.resolution.dense h).Stable (S.timeOrbit r A t) (S.timeOrbit r A t)) :
    Commute (actualSmoothedOperator S r A f hr) F := by
  let Q := actualFieldGraph S.resolution.smooth F G S.resolution.dense h
  have hs := actualAverage_graphStable S r A A f Q hf
  let B := actualSmoothedOperator S r A f hr
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hp := hs x (F x) (actualFieldGraph_rel S.resolution.smooth F G S.resolution.dense h x)
  have hq := actualFieldGraph_rel S.resolution.smooth F G S.resolution.dense h (B x)
  have hd : graphPair 0 ((B (F x):H)-(F (B x):H)) ∈ Q.space := by
    have he := Q.space.sub_mem hp hq
    change graphPair (B x:H) (B (F x):H)-graphPair (B x:H) (F (B x):H) ∈ Q.space at he
    have heq : graphPair (B x:H) (B (F x):H)-graphPair (B x:H) (F (B x):H) =
      graphPair 0 ((B (F x):H)-(F (B x):H)) := by
      apply (WithLp.equiv 2 (H×H)).injective
      apply Prod.ext
      · change (B x:H)-(B x:H) = 0
        exact sub_self _
      · rfl
    rwa [heq] at he
  exact sub_eq_zero.mp (Q.single _ hd)

#print axioms XuGap.actualAverage_chain
#print axioms XuGap.actualSmoothedOperator_apply
#print axioms XuGap.actualSmoothedOperator_contraction
#print axioms XuGap.actualSmoothedOperator_remote_commute
end XuGap
