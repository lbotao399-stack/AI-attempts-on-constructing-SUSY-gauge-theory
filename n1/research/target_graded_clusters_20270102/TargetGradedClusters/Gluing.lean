import TargetGradedClusters.Convolution

/-! Both bracketings count each pair of interchanged odd labels exactly once. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem conv_assoc (F G H : Table J) :
    conv p (conv p F G) H = conv p F (conv p G H) := by
  funext s
  refine Eq.trans ?_ ((triples s (fun a b c =>
    shuffle p a b * shuffle p a c * shuffle p b c * F a * G b * H c)).trans ?_)
  · unfold conv
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have eq := left_union p (Finset.disjoint_sdiff (s:=a) (t:=t)) (s \ t)
    rw [union_sdiff_of_subset (mem_powerset.mp ha)] at eq
    rw [eq]
    ring
  · unfold conv
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have eq := right_union p a (Finset.disjoint_sdiff (s:=b) (t:=s \ a))
    rw [union_sdiff_of_subset (mem_powerset.mp hb)] at eq
    rw [eq]
    ring

theorem conv_add (F G H : Table J) :
    conv p F (G + H) = conv p F G + conv p F H := by
  funext s
  simp only [conv,Pi.add_apply,mul_add,sum_add_distrib]

theorem add_conv (F G H : Table J) :
    conv p (F + G) H = conv p F H + conv p G H := by
  funext s
  simp only [conv,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem conv_sub (F G H : Table J) :
    conv p F (G - H) = conv p F G - conv p F H := by
  funext s
  simp only [conv,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem sub_conv (F G H : Table J) :
    conv p (F - G) H = conv p F H - conv p G H := by
  funext s
  simp only [conv,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]

theorem conv_smul (F G : Table J) (z : ℂ) :
    conv p F (z • G) = z • conv p F G := by
  funext s
  simp only [conv,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end TargetGradedClusters

#print axioms TargetGradedClusters.conv_assoc
#print axioms TargetGradedClusters.conv_add
#print axioms TargetGradedClusters.add_conv
#print axioms TargetGradedClusters.conv_sub
#print axioms TargetGradedClusters.sub_conv
#print axioms TargetGradedClusters.conv_smul
