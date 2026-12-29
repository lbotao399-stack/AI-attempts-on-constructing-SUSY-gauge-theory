import XuGap.OriginalRNClosureIntegral851
namespace XuGap
noncomputable section
open Set MeasureTheory Topology Filter
variable {X Y Z:Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
 [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
 [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
 (μ:Measure Z) [IsFiniteMeasureOnCompacts μ]
 (B:ℕ→X) (R:closure (range B)→Y) (hR:Continuous R)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

omit [NormedSpace ℂ X] [CompleteSpace X] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem originalRNDenseClosure851 {D:Set Z} (hd:Dense D) (F:Z→X) (hF:Continuous F)
    (hMem:∀ x∈D,F x∈closure (range B)):
    ∀ x,F x∈closure (range B):=by
  intro x
  exact closure_minimal hMem (isClosed_closure.preimage hF) (hd x)

include hR in
omit [NormedSpace ℂ X] [CompleteSpace X] [NormedSpace ℂ Y] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem originalRNDenseRead851 {D:Set Z} (hd:Dense D) (F:Z→X) (G:Z→Y)
    (hF:Continuous F) (hG:Continuous G) (hMem:∀ x,F x∈closure (range B))
    (hRead:∀ (x:Z),x∈D→R ⟨F x,hMem x⟩=G x):
    ∀ x,R ⟨F x,hMem x⟩=G x:=by
  intro x
  have hC:IsClosed {x:Z | R ⟨F x,hMem x⟩=G x}:=isClosed_eq (hR.comp (hF.subtype_mk _)) hG
  exact closure_minimal hRead hC (hd x)

include hR hAdd hSmul hA hS hD in
/-- It suffices to match the point operator wave on a dense countable
translation list. The compact integral is then the same original
norm-closure read, not a separately chosen selected sample. -/
theorem originalRNDenseSmearIntegral851 {D:Set Z} (hd:Dense D)
    (F:Z→X) (G:Z→Y) (f:Z→ℂ)
    (hF:Continuous F) (hG:Continuous G) (hf:Continuous f) (hc:HasCompactSupport f)
    (hMem:∀ x∈D,F x∈closure (range B))
    (hRead:∀ (x:Z) (hx:x∈D),R ⟨F x,hMem x hx⟩=G x):
    ∃ hi:(∫ x,f x•F x ∂μ)∈closure (range B),
       R ⟨∫ x,f x•F x ∂μ,hi⟩=∫ x,f x•G x ∂μ:=by
  let hm:=originalRNDenseClosure851 B hd F hF hMem
  have hr:=originalRNDenseRead851 B R hR hd F G hF hG hm hRead
  obtain ⟨hi,he⟩:=originalRNClosureIntegral851 B hAdd hSmul R hA hS hD μ
    (fun x=>f x•F x) (hf.smul hF) (hc.smul_right) (fun x=>hSmul (f x) ⟨F x,hm x⟩)
  refine ⟨hi,he.trans ?_⟩
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact (hS (f x) ⟨F x,hm x⟩).trans (congrArg (fun y:Y=>f x•y) (hr x))

#print axioms originalRNDenseClosure851
#print axioms originalRNDenseRead851
#print axioms originalRNDenseSmearIntegral851
end
end XuGap
