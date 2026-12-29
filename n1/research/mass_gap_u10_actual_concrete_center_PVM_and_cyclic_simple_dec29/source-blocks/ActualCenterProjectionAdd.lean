import XuGap.ActualCenterProjectionUnique
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterIndicator_union_disjoint (A B:Set X) (h:Disjoint A B) (x:X):
    actualCenterIndicator (A∪B) x=actualCenterIndicator A x+actualCenterIndicator B x:=by
  by_cases ha:x∈A <;> by_cases hb:x∈B <;> simp [actualCenterIndicator,ha,hb]
  exact (Set.disjoint_left.1 h ha hb).elim
theorem actualCenterProjection_add_disjoint (A B:Set X) (hA:MeasurableSet A) (hB:MeasurableSet B) (hd:Disjoint A B):
    actualCenterProjection T hT w hw A+actualCenterProjection T hT w hw B=
      actualCenterProjection T hT w hw (A∪B):=by
  rw [actualCenterProjection_read T hT w hw A hA,actualCenterProjection_read T hT w hw B hB]
  let P:=actualCenterProjectionData T hT w hw A hA
  let Q:=actualCenterProjectionData T hT w hw B hB
  apply actualCenterProjection_unique T hT w hw (A∪B) (hA.union hB) (fun n=>P.approx n+Q.approx n)
  · intro i
    let μ:=actualCenterScalarMeasure T (w i)
    have h1:=P.L2read i
    have h2:=Q.L2read i
    have hL:=h1.add h2
    simp only [zero_add] at hL
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    · exact Eventually.of_forall fun _=>bot_le
    · refine Eventually.of_forall fun n=>?_
      have he:(fun x=>(P.approx n+Q.approx n) x-actualCenterIndicator (A∪B) x)=
          (fun x=>P.approx n x-actualCenterIndicator A x)+(fun x=>Q.approx n x-actualCenterIndicator B x):=by
        funext x
        change P.approx n x+Q.approx n x-actualCenterIndicator (A∪B) x=
          P.approx n x-actualCenterIndicator A x+(Q.approx n x-actualCenterIndicator B x)
        rw [actualCenterIndicator_union_disjoint A B hd x]
        ring
      rw [he]
      exact eLpNorm_add_le
        ((P.approx n).continuous.aestronglyMeasurable.sub ((measurable_const.indicator hA).aestronglyMeasurable))
        ((Q.approx n).continuous.aestronglyMeasurable.sub ((measurable_const.indicator hB).aestronglyMeasurable)) (by norm_num)
  · intro v
    simpa only [actualCenterRealContinuous_add,map_add,ContinuousLinearMap.add_apply] using
      (P.strong v).add (Q.strong v)
#print axioms XuGap.actualCenterIndicator_union_disjoint
#print axioms XuGap.actualCenterProjection_add_disjoint
end XuGap
