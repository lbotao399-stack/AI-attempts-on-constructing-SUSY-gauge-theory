import ActualOldNativeOrderedCoarseMarkCompression432
import Step05ActualNativeInsertedPathUniformOrder432
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Restrict each actual ordered external coarse mark to the genuine
stored-link occurrence roster. This preserves every actual physical
read for ALL parameter values, so quantitative local jets need only
the local normalized directional norm, never the global lattice norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators ContDiff
variable {m:ℕ}[NeZero m]
local notation "A"=>ActualFrameInput m

def actualOldNativeMarkReadRestriction432(E:Finset (Link m))(a:A):A:=
  fun q=>if q.1∈E then a q else 0

theorem actualOldNativeMarkReadRestrictionEq432(E:Finset (Link m))(a:A)
    (e:Link m)(he:e∈E)(c:Fin 3):
    actualOldNativeMarkReadRestriction432 E a (e,c)=a (e,c):=by
  simp [actualOldNativeMarkReadRestriction432,he]

theorem actualOldNativeMarkReadRestrictionNorm432(E:Finset (Link m))(a:A)(B:ℝ)
    (hB:0≤B)(h:∀e∈E,∀c:Fin 3,|a (e,c)|≤B):
    ‖actualOldNativeMarkReadRestriction432 E a‖≤B:=by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro q
  by_cases hq:q.1∈E
  · simp only [actualOldNativeMarkReadRestriction432,hq,if_true,Real.norm_eq_abs]
    exact h q.1 hq q.2
  · simp [actualOldNativeMarkReadRestriction432,hq,hB]

theorem actualOldNativeMarkReadRestrictionSmul432(E:Finset (Link m))(a:A)(t:ℝ):
    actualOldNativeMarkReadRestriction432 E (t•a)=t•actualOldNativeMarkReadRestriction432 E a:=by
  funext q
  by_cases hq:q.1∈E <;> simp [actualOldNativeMarkReadRestriction432,hq]

theorem actualOldNativeOrderedRestrictedRead432(V:Config m)(E:Finset (Link m))(as:List A)
    (e:Link m)(he:e∈E):
    actualOldNativeOrderedInsertions432 V (as.map (actualOldNativeMarkReadRestriction432 E)) e=
      actualOldNativeOrderedInsertions432 V as e:=by
  rw [actualOldNativeOrderedInsertionProduct432,actualOldNativeOrderedInsertionProduct432]
  congr 1
  induction as with
  | nil=>rfl
  | cons a as ih=>
    simp only [List.map_cons,actualOldNativeOrderedMarkProduct432,ih]
    congr 1
    exact congrArg actualFrameExpGroup (funext (fun c=>actualOldNativeMarkReadRestrictionEq432 E a e he c))

def actualOldNativeDescriptorReadSet432(ds:List (RawTopNativePhysicalDescriptor432 m)):
    Finset (Link m):=(ds.map Prod.fst).toFinset

theorem actualOldNativeOrderedDescriptorRestrictedRead432(V:Config m)
    (ds:List (RawTopNativePhysicalDescriptor432 m))(as:List A):
    rawTopNativeInsertedWordMatrix432
      (actualOldNativeOrderedInsertions432 V (as.map (actualOldNativeMarkReadRestriction432
        (actualOldNativeDescriptorReadSet432 ds)))) ds 0=
      rawTopNativeInsertedWordMatrix432 (actualOldNativeOrderedInsertions432 V as) ds 0:=by
  rw [rawTopNativeInsertedWordMatrixGroup432,rawTopNativeInsertedWordMatrixGroup432]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro d hd
  have hm:d.1∈actualOldNativeDescriptorReadSet432 ds:=by
    unfold actualOldNativeDescriptorReadSet432
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)
  have he:=actualOldNativeOrderedRestrictedRead432 V (actualOldNativeDescriptorReadSet432 ds) as d.1 hm
  unfold rawTopNativeInsertedDescriptorGroup432
  have h0(U:Config m):actualOldPhysicalInsertedField432 U (0:A) d.1=U d.1:=by
    rw [actualOldPhysicalInsertedFieldZero432]
  rw [h0,h0,he]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMarkReadRestrictionNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedRestrictedRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedDescriptorRestrictedRead432
