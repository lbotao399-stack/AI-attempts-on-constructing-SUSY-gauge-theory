import ActualOldFiniteConnectorDQPhysicalRebound432
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! On the finite connector bank, the normalized physical DQ directional
color is uniformly continuous near the exact flat mean for all bounded
directions. Its neighbourhood is fixed before the physical period. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
open Set
noncomputable section
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][FiniteDimensional ℝ A]

theorem actualOldNormalizedMeanDirColorWeakRadius432(Q:A→Mat2)
    (hQ:∀i j,ContDiff ℝ ⊤ (fun x=>Q x i j))(x0:A)(hn:Q x0≠0)
    (B ε:ℝ)(hε:0<ε)(color:Fin 3):
    ∃r:ℝ,0<r∧∀x v v0:A,‖x-x0‖<r→‖v-v0‖<r→‖v‖≤B→‖v0‖≤B→
      |actualOldNormalizedMeanDirectionalColor432 Q x v color-
        actualOldNormalizedMeanDirectionalColor432 Q x0 v0 color|<ε:=by
  have hc:Continuous Q:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hQ i j).continuous
  have ho:IsOpen {x:A|Q x≠0}:=hc.isOpen_preimage _ isOpen_ne
  obtain ⟨R,hR,hRin⟩:=Metric.isOpen_iff.mp ho x0 hn
  let K:=Metric.closedBall x0 (R/2)
  let V:=Metric.closedBall (0:A) B
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hV:IsCompact V:=isCompact_closedBall _ _
  have hnK:∀x∈K,Q x≠0:=by
    intro x hx
    apply hRin
    have hh:dist x x0≤R/2:=hx
    exact hh.trans_lt (by linarith)
  let f:=fun xv:A×A=>actualOldNormalizedMeanDirectionalColor432 Q xv.1 xv.2 color
  have hf:ContinuousOn f (K×ˢV):=by
    intro xv hx
    exact (actualOldNormalizedMeanDirColorContinuousAt432 Q hQ xv.1 xv.2 color (hnK _ hx.1)).continuousWithinAt
  have hu:UniformContinuousOn f (K×ˢV):=(hK.prod hV).uniformContinuousOn_of_continuous hf
  obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min (R/2) δ,lt_min (by linarith) hδ,?_⟩
  intro x v v0 hx hv hB hB0
  have hxK:x∈K:=by
    change dist x x0≤R/2
    rw [dist_eq_norm]
    exact (hx.trans_le (min_le_left _ _)).le
  have hx0K:x0∈K:=by
    change dist x0 x0≤R/2
    rw [dist_self]
    linarith
  have hvV:v∈V:=by simpa [V,Metric.mem_closedBall,dist_zero_right] using hB
  have hv0V:v0∈V:=by simpa [V,Metric.mem_closedBall,dist_zero_right] using hB0
  have hdist:dist (x,v) (x0,v0)<δ:=by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,max_lt_iff]
    exact ⟨hx.trans_le (min_le_right _ _),hv.trans_le (min_le_right _ _)⟩
  have hh:=hd (x,v) (show (x,v)∈K×ˢV from ⟨hxK,hvV⟩)
    (x0,v0) (show (x0,v0)∈K×ˢV from ⟨hx0K,hv0V⟩) hdist
  simpa [f,Real.dist_eq] using hh

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "P" => ActualOldFiniteConnectorBank432 L J
local notation "Z" => FrameVec I
local notation "F" => P×(Z×Z)
local notation "xflat" => ((actualOldFiniteConnectorFlatBank432 (L:=L) (J:=J)),((0:Z),(0:Z)))

theorem actualOldFiniteConnectorDQWeakRadius432(hL:0<L)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I)(B ε:ℝ)(hε:0<ε)(color:Fin 3):
    let Q:F→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 r0 member
    ∃r:ℝ,0<r∧∀x v v0:F,‖x-xflat‖<r→‖v-v0‖<r→‖v‖≤B→‖v0‖≤B→
      |actualOldNormalizedMeanDirectionalColor432 Q x v color-
        actualOldNormalizedMeanDirectionalColor432 Q xflat v0 color|<ε:=by
  apply actualOldNormalizedMeanDirColorWeakRadius432
  · exact fun i j=>actualOldFiniteConnectorMeanEntrySmooth432 r0 member i j
  · change actualOldFiniteConnectorMean432 actualOldFiniteConnectorFlatBank432 0 0 r0 member≠0
    rw [actualOldFiniteConnectorMeanFlat432 hL]
    exact one_ne_zero
  · exact hε
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorDQWeakRadius432
