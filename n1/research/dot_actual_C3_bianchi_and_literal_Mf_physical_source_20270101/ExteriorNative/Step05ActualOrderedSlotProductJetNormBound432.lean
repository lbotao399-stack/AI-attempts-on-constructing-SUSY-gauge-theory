import Step05ActualSlotJetProductDerivative432
import Step05ActualNearStruckSlotProduct432
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Fixed total derivative order has only that many struck slots.
Native scalar product jet bound separates all unstruck near-base
mass from fixed-power derivative polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
open XuGap.MagneticGrid
variable {I M:Type*}[Fintype I][DecidableEq I]
variable (F:I→List M→ℝ→ℂ)

theorem actualOrderedSlotProductJetNormBound432 (l:List M)(s:ℝ)(near:Finset I)
    (B D:ℝ)(hB:1≤B)(hD:1≤D)
    (h0:∀i,‖F i [] s‖ ≤ (if i∈near then B else 1))
    (h1:∀i p,p≠[]→p.length≤l.length→‖F i p s‖≤D):
    ‖actualOrderedSlotProductJet432 F l s‖≤
      ((Fintype.card I:ℝ)^l.length)*(B^near.card*D^l.length):=by
  classical
  have hp (alloc:I→List M)(ha:alloc∈actualOrderedSlotAllocations432 (I:=I) l):
      ‖actualSlotJetProduct432 F alloc s‖≤B^near.card*D^l.length:=by
    let struck:Finset I:=(Finset.univ:Finset I).filter (fun i=>alloc i≠[])
    have hc:=actualOrderedSlotAllocationCount432 l alloc ha
    have hk:struck.card≤l.length:=actualOrderedSlotAllocationStruckCount432 l alloc ha
    have hlen (i:I):(alloc i).length≤l.length:=by
      rw [←hc]
      exact Finset.single_le_sum (f:=fun j=>(alloc j).length) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    unfold actualSlotJetProduct432
    rw [norm_prod]
    calc
      _≤∏i:I,if i∈struck then D else if i∈near then B else 1:=by
        apply Finset.prod_le_prod (fun i _=>norm_nonneg _)
        intro i _
        by_cases h:alloc i=[]
        · simpa [struck,h] using h0 i
        · simpa [struck,h] using h1 i (alloc i) h (hlen i)
      _≤B^near.card*(∏i∈struck,D):=
        actualNearStruckSlotProduct432 near struck B (fun _=>D) hB
          (fun _=>le_trans zero_le_one hD)
      _≤_:=by rw [Finset.prod_const]; exact
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hk) (pow_nonneg (le_trans zero_le_one hB) _)
  have hnorm:∀xs:List ℂ,‖xs.sum‖≤(xs.map norm).sum:=by
    intro xs
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      simp only [List.sum_cons,List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add_right ih _)
  unfold actualOrderedSlotProductJet432
  calc
    _≤((actualOrderedSlotAllocations432 (I:=I) l).map
        (fun alloc=>‖actualSlotJetProduct432 F alloc s‖)).sum:=by
      simpa [List.map_map,Function.comp_def] using hnorm
        ((actualOrderedSlotAllocations432 (I:=I) l).map (fun alloc=>actualSlotJetProduct432 F alloc s))
    _≤((actualOrderedSlotAllocations432 (I:=I) l).length:ℝ)*(B^near.card*D^l.length):=by
      generalize actualOrderedSlotAllocations432 (I:=I) l=xs at *
      induction xs with
      | nil=>simp
      | cons a xs ih=>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        have ha:=hp a (by simp)
        have hx:=ih (fun a ha=>hp a (by simp [ha]))
        linarith
    _=_:=by rw [actualOrderedSlotAllocationsLength432,Nat.cast_pow]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrderedSlotProductJetNormBound432

