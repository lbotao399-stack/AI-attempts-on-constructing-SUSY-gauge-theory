import XuGap.ActualCenterProjectionFiniteUnion
import XuGap.ActualCenterProjectionMass
import XuGap.ActualCenterStrongDense
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 (A:ℕ→Set X) (hA:∀ n,MeasurableSet (A n))
 (hD:Pairwise (fun n m=>Disjoint (A n) (A m)))
theorem actualCenterProjection_contraction (U:Set X) (hU:MeasurableSet U):
    ‖actualCenterProjection T hT w hw U‖≤1:=by
  rw [actualCenterProjection_read T hT w hw U hU]
  exact (actualCenterProjectionData T hT w hw U hU).contraction
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
include hA in
theorem actualCenterUnionTail_measurable (t:Finset ℕ):
    MeasurableSet ((⋃ n,A n) \ actualCenterFiniteUnion A t):=
  (MeasurableSet.iUnion hA).diff (actualCenterFiniteUnion_measurable A hA t)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
include hA in
theorem actualCenterUnionTail_limit (μ:Measure X) [IsFiniteMeasure μ]:
    Tendsto (fun t:Finset ℕ=>μ ((⋃ n,A n) \ actualCenterFiniteUnion A t)) atTop (𝓝 0):=by
  let D:=fun t:Finset ℕ=>(⋃ n,A n) \ actualCenterFiniteUnion A t
  have hanti:Antitone D:=by
    intro s t hst
    exact Set.diff_subset_diff_right (by
      intro x hx
      obtain ⟨n,hn,h⟩:=by simpa [actualCenterFiniteUnion] using hx
      exact Set.mem_iUnion.2 ⟨n,Set.mem_iUnion.2 ⟨hst hn,h⟩⟩)
  have he:(⋂ t,D t)=∅:=by
    ext x
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
    intro h
    obtain ⟨n,hn⟩:=Set.mem_iUnion.1 ((h ∅).1)
    exact (h {n}).2 (by simp [actualCenterFiniteUnion,hn])
  have hh :=
    tendsto_measure_iInter_atTop (μ:=μ)
      (fun t=>(actualCenterUnionTail_measurable A hA t).nullMeasurableSet) hanti
      ⟨∅,measure_ne_top μ _⟩
  rw [he] at hh
  simpa only [Function.comp_def,MeasureTheory.measure_empty] using hh
include hA hD in
theorem actualCenterProjection_union (v:H):
    HasSum (fun i=>actualCenterProjection T hT w hw (A i) v)
      (actualCenterProjection T hT w hw (⋃ n,A n) v):=by
  let P:=actualCenterProjection T hT w hw
  let U:=⋃ n,A n
  let D:=fun t:Finset ℕ=>U \ actualCenterFiniteUnion A t
  have hU:MeasurableSet U:=MeasurableSet.iUnion hA
  have hEq(t:Finset ℕ):P U-P (actualCenterFiniteUnion A t)=P (D t):=by
    have hsub:=actualCenterFiniteUnion_subset A t
    have hu:actualCenterFiniteUnion A t∪D t=U:=Set.union_diff_cancel hsub
    have hd:Disjoint (actualCenterFiniteUnion A t) (D t):=Set.disjoint_sdiff_right
    have hh:=actualCenterProjection_add_disjoint T hT w hw (actualCenterFiniteUnion A t) (D t)
      (actualCenterFiniteUnion_measurable A hA t) (actualCenterUnionTail_measurable A hA t) hd
    rw [hu] at hh
    change P (actualCenterFiniteUnion A t)+P (D t)=P U at hh
    rw [←hh,add_sub_cancel_left]
  have hW(i:ℕ):Tendsto (fun t:Finset ℕ=>P (actualCenterFiniteUnion A t) (w i)) atTop (𝓝 (P U (w i))):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let μ:=actualCenterScalarMeasure T (w i)
    letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure μ:=inferInstance
    have hlim:=actualCenterUnionTail_limit A hA μ
    have hr:= (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hlim
    have hnorm(t:Finset ℕ):‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖^2=(μ (D t)).toReal:=by
      rw [←norm_sub_rev,←ContinuousLinearMap.sub_apply,hEq]
      exact actualCenterProjection_mass T hT w hw (D t) (actualCenterUnionTail_measurable A hA t) i
    have hh:Tendsto (fun t:Finset ℕ=>‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖^2) atTop (𝓝 0):=by
      simpa only [Function.comp_def,ENNReal.toReal_zero,hnorm] using hr
    have he:=Real.continuous_sqrt.continuousAt.tendsto.comp hh
    have hs(t:Finset ℕ):Real.sqrt (‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖^2)=
      ‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖:=Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def,Real.sqrt_zero,hs] using he
  have hStrong:=actualCenterStrongFromDense atTop (fun t:Finset ℕ=>P (actualCenterFiniteUnion A t)) (P U)
    (fun t=>actualCenterProjection_contraction T hT w hw _ (actualCenterFiniteUnion_measurable A hA t))
    (actualCenterProjection_contraction T hT w hw U hU) w hw hW v
  change Tendsto (fun t:Finset ℕ=>∑ i∈t,P (A i) v) atTop (𝓝 (P U v))
  have hEqS (t:Finset ℕ): (∑ i∈t,P (A i) v)=P (actualCenterFiniteUnion A t) v:=by
    rw [←ContinuousLinearMap.sum_apply]
    change ((∑ i∈t,actualCenterProjection T hT w hw (A i)) v)=_
    rw [actualCenterProjection_finiteSum T hT w hw A hA hD]
  simp_rw [hEqS]
  exact hStrong
#print axioms XuGap.actualCenterUnionTail_limit
#print axioms XuGap.actualCenterProjection_union
end XuGap
