import TargetGradedClusters.Gluing

/-! Multiplying a coefficient by its degree gives a derivation, with no parity sign. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def deg (F : Table J) : Table J := fun s => s.card * F s

omit [LinearOrder J] in
theorem deg_add (F G : Table J) : deg (F + G) = deg F + deg G := by
  funext s
  simp [deg,mul_add]

omit [LinearOrder J] in
theorem deg_sub (F G : Table J) : deg (F - G) = deg F - deg G := by
  funext s
  simp [deg,mul_sub]

omit [LinearOrder J] in
theorem deg_smul (F : Table J) (z : ℂ) : deg (z • F) = z • deg F := by
  funext s
  simp [deg,mul_left_comm]

theorem deg_unit : deg (unitTable : Table J) = 0 := by
  funext s
  by_cases h : s = ∅ <;> simp [deg,unitTable,h]

theorem deg_conv (F G : Table J) :
    deg (conv p F G) = conv p (deg F) G + conv p F (deg G) := by
  funext s
  simp only [deg,conv,Pi.add_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have h : ((s \ t).card : ℂ) + t.card = s.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp ht)
  rw [← h]
  ring

theorem clean (F : Table J) : deg (F - unitTable) = deg F := by
  rw [deg_sub,deg_unit,sub_zero]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.deg
#print axioms TargetGradedClusters.deg_add
#print axioms TargetGradedClusters.deg_sub
#print axioms TargetGradedClusters.deg_smul
#print axioms TargetGradedClusters.deg_unit
#print axioms TargetGradedClusters.deg_conv
#print axioms TargetGradedClusters.clean
