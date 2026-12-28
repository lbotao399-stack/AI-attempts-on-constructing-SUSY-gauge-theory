import XuGap.GradedCopies

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Two independent exterior fields with one ordered list of tests

The second operator is the raw auxiliary field. The first may
already carry a centered contact. Both differentiation operations
have the same anticommutator with the combined field.
-/

variable {I : Type}

def product (W V : Ket I) : Twins I := W.smulRight V

theorem product_apply (W V : Ket I) (a b : Bra I) :
    product W V a b = W a * V b := rfl

variable [Fintype I] (M : Matrix I I ℂ)

def joint (f : Test I) : OnTwins I :=
  left (centered M f) + other (raw f)

theorem joint_eval (f : Test I) (F : Twins I) (a b : Bra I) :
    joint M f F a b = F (centered M f a) b + F (parity a) (raw f b) := rfl

def excess (z : Test I) : OnTwins I :=
  other (remove z) - left (remove z)

theorem excess_eval (z : Test I) (F : Twins I) (a b : Bra I) :
    excess z F a b = F (parity a) (remove z b) - F (remove z a) b := rfl

theorem excess_empty (z : Test I) (F : Twins I) : read (excess z F) = 0 := by
  rw [read_apply,excess_eval,remove_empty,map_zero,map_zero,LinearMap.zero_apply,sub_self]

theorem excess_anti (z f : Test I) (F : Twins I) :
    joint M f (excess z F) = -excess z (joint M f F) := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp only [joint_eval,excess_eval,parity_centered,remove_centered,parity_remove,
    remove_raw,parity_parity,LinearMap.neg_apply,map_neg,map_sub,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply]
  abel

theorem forget_excess (l : List (Test I)) (z : Test I) (F : Twins I) :
    read ((l.map (joint M)).prod (excess z F)) = 0 := by
  induction l using List.reverseRecOn generalizing F with
  | nil => exact excess_empty z F
  | append_singleton l x ih =>
    rw [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
      Module.End.mul_apply,excess_anti,map_neg,map_neg,ih,neg_zero]

#print axioms XuGap.OriginalMeasure.Occupied.product_apply
#print axioms XuGap.OriginalMeasure.Occupied.joint_eval
#print axioms XuGap.OriginalMeasure.Occupied.excess_eval
#print axioms XuGap.OriginalMeasure.Occupied.excess_empty
#print axioms XuGap.OriginalMeasure.Occupied.excess_anti
#print axioms XuGap.OriginalMeasure.Occupied.forget_excess

end XuGap.OriginalMeasure.Occupied
