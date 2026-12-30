import WkOrderClaim

/-!
# Propagation through ordered products without swapping any field factors
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem ordered : Ordered := by
  intro T D s l c
  induction l with
  | nil => exact Eventually.of_forall fun n => by simp
  | cons a l ih =>
    have e := s a.1 a.2 (c a (List.mem_cons_self ..))
    filter_upwards [e,ih (fun b h => c b (List.mem_cons_of_mem _ h))] with n r h
    simp only [List.map_cons,List.prod_cons]
    rw [← mul_assoc,r,mul_assoc,h,← mul_assoc]

#print axioms WeakWard.ordered
end WeakWard
