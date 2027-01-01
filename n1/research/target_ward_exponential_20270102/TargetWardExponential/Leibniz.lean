import TargetWardExponential.Mark

/-! Leibniz with any right factor. The left factor is supported on even subwords. Freshness is imposed only where the identity is evaluated. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem split_right {F : Table J} (G : Table J) {i : J} {s a : Finset J}
    (e : Pure p F) (u : i ∉ s) (g : a ⊆ s) :
    shuffle p {i} s * (shuffle p a (insert i s \ a) * F a * G (insert i s \ a)) =
    shuffle p a (s \ a) * F a * mark p i G (s \ a) := by
  by_cases h : F a = 0
  · simp [h]
  have q : i ∉ a := fun w => u (g w)
  have t : i ∉ s \ a := fun w => u (mem_sdiff.mp w).1
  have k := right_sign p q t disjoint_sdiff (e a h)
  rw [union_sdiff_of_subset g] at k
  rw [insert_sdiff_of_notMem s q,mark,← mul_assoc,← mul_assoc,k]
  ring

theorem product_rule {F : Table J} (G : Table J) {i : J} {s : Finset J}
    (e : Pure p F) (u : i ∉ s) :
    mark p i (conv p F G) s =
      conv p (mark p i F) G s + conv p F (mark p i G) s := by
  rw [mark,conv,sum_powerset_insert u,mul_add,add_comm,mul_sum,mul_sum,conv,conv]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ h => split_left p F G u (mem_powerset.mp h))
    (sum_congr rfl fun _ h => split_right p G e u (mem_powerset.mp h))

theorem mark_add (F G : Table J) (i : J) : mark p i (F+G) = mark p i F + mark p i G := by
  funext s
  simp only [mark,Pi.add_apply,mul_add]

theorem mark_scale (F : Table J) (c : ℂ) (i : J) : mark p i (c • F) = c • mark p i F := by
  funext s
  simp only [mark,Pi.smul_apply,smul_eq_mul]
  ring

end
end TargetWardExponential

#print axioms TargetWardExponential.split_right
#print axioms TargetWardExponential.product_rule
#print axioms TargetWardExponential.mark_add
#print axioms TargetWardExponential.mark_scale
