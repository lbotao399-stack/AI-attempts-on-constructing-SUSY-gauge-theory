import Step05ActualNativeUniformIBorelLocalBranch432

/-! One weak radius before frame roster I/L for actual selected
Borel frame jets. The genuine logarithm cap is linear in ε; choose
strictly inside both the actual uniformly bounded Hessian chart
and the genuine completed-Y high-order radius. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
open Filter Topology

theorem rawTopNativeActualWeakRadiusInside432(r δF:ℝ)(hr:0<r)(hδ:0<δF):
    ∃ε:ℝ,0<ε∧ε<δF∧ε≤actualOldNativeUniformDeltaF432∧ε<r∧3*actualOldNativeUniformLogBound432 ε<r:=by
  let C:ℝ:=3*(Real.pi/2)*(Real.pi/2+2)*12
  have hC:0≤C:=by unfold C;positivity
  let ε:=min (δF/2) (min (actualOldNativeUniformDeltaF432/2) (r/(2*(1+C))))
  have hpos:0<2*(1+C):=by linarith
  have hε:0<ε:=lt_min (by positivity) (lt_min (by linarith [actualOldNativeUniformThresholdSpec432.2.1]) (div_pos hr hpos))
  have hεδ:ε≤δF/2:=min_le_left _ _
  have hεu:ε≤actualOldNativeUniformDeltaF432/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hεr:ε≤r/(2*(1+C)):=(min_le_right _ _).trans (min_le_right _ _)
  have her:ε<r:=hεr.trans_lt ((div_lt_iff₀ hpos).2 (by nlinarith))
  have hCr:C*ε<r:=by
    apply (mul_le_mul_of_nonneg_left hεr hC).trans_lt
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ hpos).2 (by nlinarith)
  refine ⟨ε,hε,by linarith,by linarith [actualOldNativeUniformThresholdSpec432.2.1],her,?_⟩
  have he:3*actualOldNativeUniformLogBound432 ε=C*ε:=by unfold actualOldNativeUniformLogBound432 C;ring
  rw [he];exact hCr

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualWeakRadiusInside432
