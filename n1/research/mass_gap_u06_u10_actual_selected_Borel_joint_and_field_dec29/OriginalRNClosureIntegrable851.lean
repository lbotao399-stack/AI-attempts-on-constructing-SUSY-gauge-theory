import XuGap.OriginalRNClosureDenseIntegral851
namespace XuGap
noncomputable section
open Set MeasureTheory Topology Filter
variable {X Y Z:Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
 [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
 [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
 (μ:Measure Z) (B:ℕ→X) (R:closure (range B)→Y) (hR:Continuous R)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

include hAdd hSmul hA hS hD in
theorem originalRNClosureIntegralIntegrable851 (F:Z→X)
    (hF:Continuous F) (hC:Integrable F μ) (hMem:∀ x,F x∈closure (range B)):
    ∃ hInt:(∫ x,F x ∂μ)∈closure (range B),
       R ⟨∫ x,F x ∂μ,hInt⟩=∫ x,R ⟨F x,hMem x⟩ ∂μ:=by
  let C:=originalRNClosedLinearSpace851 B hAdd hSmul
  letI:CompleteSpace C:=isClosed_closure.completeSpace_coe
  let G:Z→C:=fun x=>⟨F x,hMem x⟩
  have hG:Continuous G:=hF.subtype_mk _
  have hI:Integrable G μ:=hC.norm.mono' hG.aestronglyMeasurable (Eventually.of_forall fun _=>le_rfl)
  have hEq:((∫ x,G x ∂μ:C):X)=∫ x,F x ∂μ:=
    (C.subtypeL.integral_comp_comm hI).symm
  refine ⟨hEq ▸ (∫ x,G x ∂μ:C).property,?_⟩
  have hE:(⟨∫ x,F x ∂μ,hEq ▸ (∫ x,G x ∂μ:C).property⟩:closure (range B))=∫ x,G x ∂μ:=Subtype.ext hEq.symm
  rw [hE]
  exact ((originalRNClosedLinearMap851 B hAdd hSmul R hA hS hD).integral_comp_comm hI).symm

include hR hAdd hSmul hA hS hD in
theorem originalRNDenseSmearIntegrable851 {D:Set Z} (hd:Dense D)
    (F:Z→X) (G:Z→Y) (f:Z→ℂ)
    (hF:Continuous F) (hG:Continuous G) (hf:Continuous f) (hc:Integrable (fun x=>f x•F x) μ)
    (hMem:∀ x∈D,F x∈closure (range B))
    (hRead:∀ (x:Z) (hx:x∈D),R ⟨F x,hMem x hx⟩=G x):
    ∃ hi:(∫ x,f x•F x ∂μ)∈closure (range B),
       R ⟨∫ x,f x•F x ∂μ,hi⟩=∫ x,f x•G x ∂μ:=by
  let hm:=originalRNDenseClosure851 B hd F hF hMem
  have hr:=originalRNDenseRead851 B R hR hd F G hF hG hm hRead
  obtain ⟨hi,he⟩:=originalRNClosureIntegralIntegrable851 μ B R hAdd hSmul hA hS hD
    (fun x=>f x•F x) (hf.smul hF) hc (fun x=>hSmul (f x) ⟨F x,hm x⟩)
  refine ⟨hi,he.trans ?_⟩
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact (hS (f x) ⟨F x,hm x⟩).trans (congrArg (fun y:Y=>f x•y) (hr x))

#print axioms originalRNClosureIntegralIntegrable851
#print axioms originalRNDenseSmearIntegrable851
end
end XuGap
