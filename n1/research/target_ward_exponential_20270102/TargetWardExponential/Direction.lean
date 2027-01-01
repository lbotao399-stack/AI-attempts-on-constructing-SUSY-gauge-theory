import TargetWardExponential.Sums

/-! A profile may take values in any finite list of marked field directions. The coefficients are functions of the source, represented by full tables. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {L S : Finset J} {A : J → Table J}

theorem act_product (F G : Table J) (a : Marked p L A) (q : Disjoint L S) :
    act p L A (conv p F G) S =
      conv p (act p L A F) G S + conv p F (act p L A G) S := by
  rw [act,act,act,sum_left,sum_right,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,← sum_add_distrib]
  exact sum_congr rfl fun i r =>
    along_product p F G (disjoint_left.mp q r) (a i r)

theorem act_add (F G : Table J) :
    act p L A (F+G) = act p L A F + act p L A G := by
  simp only [act,along,mark_add,conv_add,sum_add_distrib]

theorem act_neg (F : Table J) :
    act p L A (-F) = -act p L A F := by
  have e (i : J) : mark p i (-F) = -mark p i F := by
    funext s
    simp [mark]
  simp only [act,along,e,conv_neg,sum_neg_distrib]

theorem act_agree {F G : Table J} (a : Agree (L ∪ S) F G) :
    Agree S (act p L A F) (act p L A G) := by
  intro s w
  rw [act,act,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i b => right_agree p (A i) (mark_agree p i ?_)
  intro t h
  exact a t (h.trans (insert_subset (mem_union_left _ b)
    (w.trans subset_union_right)))

theorem exp_rule [Fintype J] {u : Table J} (z : u ∅ = 0) (h : Pure p u) (q : Disjoint L S) :
    act p L A (expTable p u) S = conv p (expTable p u) (act p L A u) S := by
  rw [act,act,sum_right,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i b => ?_
  unfold along
  rw [right_agree p _ (chain_on p (disjoint_left.mp q b) z h),
    ← conv_assoc,conv_swap p (A i) _ (exp_even p h),conv_assoc]

end
end TargetWardExponential

#print axioms TargetWardExponential.act_product
#print axioms TargetWardExponential.act_add
#print axioms TargetWardExponential.act_neg
#print axioms TargetWardExponential.act_agree
#print axioms TargetWardExponential.exp_rule
