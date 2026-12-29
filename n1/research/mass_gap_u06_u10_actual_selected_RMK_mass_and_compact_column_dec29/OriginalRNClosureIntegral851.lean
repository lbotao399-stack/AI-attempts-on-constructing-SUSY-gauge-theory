import XuGap.OriginalU06RNLocalityTest851
import XuGap.ActualCommonRNPrimitiveActualClosureCstar
namespace XuGap
noncomputable section
open Set MeasureTheory Topology Filter
variable {X Y:Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
 [NormedAddCommGroup Y] [NormedSpace ℂ Y]
 (B:ℕ→X)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))

def originalRNClosedLinearSpace851:Submodule ℂ X where
  carrier:=closure (range B)
  zero_mem':=by simpa using hSmul 0 ⟨B 0,subset_closure (mem_range_self 0)⟩
  add_mem':=fun ha hb=>hAdd ⟨_,ha⟩ ⟨_,hb⟩
  smul_mem':=fun c x hx=>hSmul c ⟨x,hx⟩

variable (R:closure (range B)→Y)
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

def originalRNClosedLinearMap851:(originalRNClosedLinearSpace851 B hAdd hSmul)→L[ℂ]Y:=by
  let L:(originalRNClosedLinearSpace851 B hAdd hSmul)→ₗ[ℂ]Y:={
    toFun:=R
    map_add':=hA
    map_smul':=hS }
  apply L.mkContinuous 1
  intro x
  have h0:R (⟨0,(originalRNClosedLinearSpace851 B hAdd hSmul).zero_mem⟩:closure (range B))=0:=by
    simpa using hS 0 ⟨B 0,subset_closure (mem_range_self 0)⟩
  change ‖R x‖≤1*‖(x:X)‖
  have hd:=hD x (⟨0,(originalRNClosedLinearSpace851 B hAdd hSmul).zero_mem⟩:closure (range B))
  rw [h0,dist_zero_right] at hd
  simpa only [Subtype.dist_eq,dist_zero_right,one_mul] using hd

variable [CompleteSpace X] [CompleteSpace Y]
  {Z:Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  (μ:Measure Z) [IsFiniteMeasureOnCompacts μ]

include hAdd hSmul hA hS hD in
/-- The actual closed operator roster contains the compact Bochner
integral; its already-selected norm contractive linear map takes the
same integral to the integral of literal selected values. -/
theorem originalRNClosureIntegral851 (F:Z→X)
    (hF:Continuous F) (hC:HasCompactSupport F) (hMem:∀ x,F x∈closure (range B)):
    ∃ hInt:(∫ x,F x ∂μ)∈closure (range B),
       R ⟨∫ x,F x ∂μ,hInt⟩=∫ x,R ⟨F x,hMem x⟩ ∂μ:=by
  let C:=originalRNClosedLinearSpace851 B hAdd hSmul
  letI:CompleteSpace C:=isClosed_closure.completeSpace_coe
  let G:Z→C:=fun x=>⟨F x,hMem x⟩
  have hG:Continuous G:=hF.subtype_mk _
  have hG0:HasCompactSupport G:=by
    unfold HasCompactSupport at *
    have hSupp:Function.support G=Function.support F:=by
      ext x
      change (G x≠0)↔(F x≠0)
      constructor
      · intro hn hz;apply hn;apply Subtype.ext;exact hz
      · intro hn hz;apply hn;exact congrArg (fun x:C=>(x:X)) hz
    rw [tsupport,hSupp]
    exact hC
  have hI:=hG.integrable_of_hasCompactSupport (μ:=μ) hG0
  have hEq:((∫ x,G x ∂μ:C):X)=∫ x,F x ∂μ:=
    (C.subtypeL.integral_comp_comm hI).symm
  refine ⟨hEq ▸ (∫ x,G x ∂μ:C).property,?_⟩
  have hE:(⟨∫ x,F x ∂μ,hEq ▸ (∫ x,G x ∂μ:C).property⟩:closure (range B))=∫ x,G x ∂μ:=Subtype.ext hEq.symm
  rw [hE]
  exact ((originalRNClosedLinearMap851 B hAdd hSmul R hA hS hD).integral_comp_comm hI).symm

#print axioms originalRNClosedLinearMap851
#print axioms originalRNClosureIntegral851
end
end XuGap
