import XuGap.OriginalNativeLocalOpenPatch944
import XuGap.OriginalNativeRawLinkMarginal944

namespace XuGap
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
variable {I J:Type} [Fintype I] [Fintype J]
set_option maxHeartbeats 1200000

/-- Original physical full raw roster I⊕J, one fixed local open
product patch on I. Unselected raw links integrate to one exactly. -/
theorem originalNativeLocalPatchRead944 (y B:ℝ) (hy:0≤y) (hB:y≤B) (q:I⊕J→SU2)
    (P:I→Set SU2) (hP:∀ i,IsOpen (P i)) (hn:∀ i,(P i).Nonempty):
    0<(∏ i,Real.exp (-2*B)*(gaugeHaar (P i)).toReal) ∧
    (∏ i,Real.exp (-2*B)*(gaugeHaar (P i)).toReal)≤
      ∫ v:I⊕J→SU2,
        (∏ i,(P i).indicator (fun _:SU2=>(1:ℝ)) (v (Sum.inl i)))*
          originalRawRosterDensity944 y q v ∂(Measure.pi fun _=>gaugeHaar):=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  let f:I⊕J→SU2→ℝ:=Sum.elim
    (fun i u=>(P i).indicator (originalNativeBondDensity944 y (q (Sum.inl i))) u)
    (fun j u=>originalNativeBondDensity944 y (q (Sum.inr j)) u)
  have h (v:I⊕J→SU2):
      (∏ i,(P i).indicator (fun _:SU2=>(1:ℝ)) (v (Sum.inl i)))*
        originalRawRosterDensity944 y q v=∏ i,f i (v i):=by
    unfold originalRawRosterDensity944
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type,←mul_assoc,←Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi:v (Sum.inl i)∈P i <;> simp [f,hi]
  simp_rw [h]
  change _ ∧ _≤∫ v:I⊕J→SU2,∏ i,f i (v i)
  rw [integral_fintype_prod_eq_prod,Fintype.prod_sum_type]
  have hj(j:J): (∫ u,f (Sum.inr j) u)=1:=originalNativeBondUnit944 y hy _
  simp_rw [hj,Finset.prod_const_one,mul_one]
  have hi(i:I): (∫ u,f (Sum.inl i) u)=∫ u in P i,originalNativeBondDensity944 y (q (Sum.inl i)) u ∂gaugeHaar:=by
    change (∫ u,(P i).indicator (originalNativeBondDensity944 y (q (Sum.inl i))) u ∂gaugeHaar)=_
    exact integral_indicator (hP i).measurableSet
  simp_rw [hi]
  exact originalNativeProductPatchFloor944 (I:=I) y B hy hB (fun i:I=>q (Sum.inl i)) P hP hn

#print axioms originalNativeLocalPatchRead944
end
end XuGap
