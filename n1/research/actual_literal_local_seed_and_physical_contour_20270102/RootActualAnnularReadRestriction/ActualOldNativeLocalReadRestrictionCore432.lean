import ActualOldNativePhysicalInputInsertion432
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Exact original local mark restriction, split unchanged from the
ordered read restriction file; no ordered-path import needed. -/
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

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMarkReadRestrictionNorm432
