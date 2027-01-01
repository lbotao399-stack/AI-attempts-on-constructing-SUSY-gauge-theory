import TargetWardExponential.Action

/-! Restriction is an algebra map. All finite changes are compatible with omission of any subset of source occurrences. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem restrict_word (S : Finset J) (F G : Table J) :
    restrictTo S (conv p F G) = conv p (restrictTo S F) (restrictTo S G) := by
  funext s
  by_cases q : s ⊆ S
  · rw [restrictTo,if_pos q]
    refine sum_congr rfl fun a h => ?_
    rw [restrictTo,if_pos ((mem_powerset.mp h).trans q),
      restrictTo,if_pos (sdiff_subset.trans q)]
  simp only [restrictTo,q,↓reduceIte,conv]
  symm
  apply sum_eq_zero
  intro a r
  by_cases w : a ⊆ S
  · have e : ¬ s \ a ⊆ S := fun v => q (by
      simpa only [union_sdiff_of_subset (mem_powerset.mp r)] using union_subset w v)
    simp [e]
  simp [w]

theorem restrict_unit (S : Finset J) :
    restrictTo S unitTable = unitTable := by
  funext s
  by_cases w : s = ∅ <;> simp [w,unitTable,restrictTo]

theorem restrict_power (S : Finset J) (F : Table J) (n : ℕ) :
    restrictTo S (power p F n) = power p (restrictTo S F) n := by
  induction n with
  | zero => exact restrict_unit _
  | succ n h => rw [power,restrict_word,h,power]

theorem restrict_exp [Fintype J] (S : Finset J) (F : Table J) :
    restrictTo S (expTable p F) = expTable p (restrictTo S F) := by
  unfold expTable
  generalize Fintype.card J = n
  induction n with
  | zero => exact restrict_unit _
  | succ n h =>
    rw [poly,poly,← h,← restrict_power p S F (n+1)]
    funext s
    by_cases w : s ⊆ S <;> simp [restrictTo,w]

theorem restrict_change [Fintype J] (S : Finset J) (u Z : Table J) :
    restrictTo S (changeBy p u Z) = changeBy p (restrictTo S u) (restrictTo S Z) := by
  have v : restrictTo S (-u) = -restrictTo S u := by
    funext s
    by_cases w : s ⊆ S <;> simp [restrictTo,w]
  rw [changeBy,changeBy,restrict_word,restrict_exp,v]

end
end TargetWardExponential

#print axioms TargetWardExponential.restrict_word
#print axioms TargetWardExponential.restrict_unit
#print axioms TargetWardExponential.restrict_power
#print axioms TargetWardExponential.restrict_exp
#print axioms TargetWardExponential.restrict_change
