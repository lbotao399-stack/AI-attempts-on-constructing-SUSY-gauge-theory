import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Positive sum of genuine distinct label subsets hitting
one actual complete physical root subroster. No probability
factorization or equality of signed integrands. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Label:Type}[DecidableEq Label]

theorem actualOldPositiveSubsetExpSum432(J:Finset Label)(a:Label→ℝ):
    (∑S∈J.powerset,∏l∈S,(Real.exp (a l)-1))=
      Real.exp (∑l∈J,a l):=by
  rw [←Finset.prod_one_add,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  ring

theorem actualOldPositiveSubsetMissEq432(J T:Finset Label):
    J.powerset.filter (fun S=>Disjoint S T)=(J\T).powerset:=by
  ext S
  simp only [Finset.mem_filter,Finset.mem_powerset,Finset.disjoint_left,Finset.subset_iff,Finset.mem_sdiff]
  aesop

theorem actualOldPositiveRootHitSubsetsExact432(J T:Finset Label)(a:Label→ℝ):
    (∑S∈J.powerset.filter (fun S=>¬Disjoint S T),∏l∈S,(Real.exp (a l)-1))=
      Real.exp (∑l∈J,a l)-Real.exp (∑l∈J\T,a l):=by
  have h:=Finset.sum_filter_add_sum_filter_not J.powerset
    (fun S=>Disjoint S T) (fun S=>∏l∈S,(Real.exp (a l)-1))
  rw [actualOldPositiveSubsetMissEq432,actualOldPositiveSubsetExpSum432,
    actualOldPositiveSubsetExpSum432] at h
  linarith

/-- Each actual selected labelled factor has an independent
positive majorant exp(a)-1 for nonnegative a. The hit test is
the original complete structural physical root subroster T,
not numerical nonzero. The full exponent bound is one actual
same Used chart source. -/
theorem actualOldPositiveRootHitSubsetsBound432(J T:Finset Label)(a h:Label→ℝ)
    (hT:T⊆J)(ha:∀l∈J,0≤a l)(hh:∀l∈J,0≤h l∧h l≤Real.exp (a l)-1):
    (∑S∈J.powerset.filter (fun S=>¬Disjoint S T),∏l∈S,h l)≤
      (∑l∈T,a l)*Real.exp (∑l∈J,a l):=by
  calc
    _≤∑S∈J.powerset.filter (fun S=>¬Disjoint S T),∏l∈S,(Real.exp (a l)-1):=by
      apply Finset.sum_le_sum
      intro S hS
      have hs:S⊆J:=Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      apply Finset.prod_le_prod
      · intro l hl;exact (hh l (hs hl)).1
      · intro l hl;exact (hh l (hs hl)).2
    _=Real.exp (∑l∈J,a l)-Real.exp (∑l∈J\T,a l):=
      actualOldPositiveRootHitSubsetsExact432 J T a
    _=(1-Real.exp (-(∑l∈T,a l)))*Real.exp (∑l∈J,a l):=by
      have hsum:=Finset.sum_sdiff hT (f:=a)
      rw [show (∑l∈J\T,a l)=(∑l∈J,a l)+(-(∑l∈T,a l)) by linarith,Real.exp_add]
      ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (-(∑l∈T,a l))]

end
end Step17Source.Occupied.Marked
