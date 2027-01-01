import TargetWardExponential.Leibniz
import TargetWardExponential.Log

/-! Equality on a sublist and all its subsets is the information needed for multiplying a marked reading by an arbitrary table. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
omit [LinearOrder J] in
def Agree (S : Finset J) (F G : Table J) := ∀ s ⊆ S, F s = G s

theorem mul_agree {S : Finset J} {F G H K : Table J} (a : Agree S F G) (b : Agree S H K) :
    Agree S (conv p F H) (conv p G K) := by
  intro s r
  exact sum_congr rfl fun t i => by
    rw [a t ((mem_powerset.mp i).trans r),b (s \ t) (sdiff_subset.trans r)]

theorem right_agree {S : Finset J} (F : Table J) {G H : Table J} (e : Agree S G H) :
    conv p F G S = conv p F H S :=
  mul_agree p (F:=F) (G:=F) (fun _ _ => rfl) e S (Subset.refl S)

theorem mark_agree {S : Finset J} (i : J) {F G : Table J} (e : Agree (insert i S) F G) :
    Agree S (mark p i F) (mark p i G) := by
  intro s h
  rw [mark,mark,e _ (insert_subset_insert i h)]

theorem mark_power {i : J} {s : Finset J} (v : i ∉ s)
    {F : Table J} (h : Pure p F) (n : ℕ) :
    mark p i (power p F (n+1)) s =
      ((n:ℂ)+1) * conv p (power p F n) (mark p i F) s := by
  induction n generalizing s with
  | zero => simp [power,conv_unit,unit_conv]
  | succ n ih =>
    rw [power,product_rule p _ h v]
    have r : Agree s (mark p i (power p F (n+1)))
        (((n:ℂ)+1) • conv p (power p F n) (mark p i F)) := by
      intro t b
      exact ih (fun e => v (b e))
    rw [right_agree p F r,conv_smul,Pi.smul_apply,smul_eq_mul,← conv_assoc,
      conv_swap p _ _ (even_power p h (n+1)),Nat.cast_succ]
    change _ + _ * conv p (power p F (n+1)) (mark p i F) s = _
    ring

end
end TargetWardExponential

#print axioms TargetWardExponential.Agree
#print axioms TargetWardExponential.mul_agree
#print axioms TargetWardExponential.right_agree
#print axioms TargetWardExponential.mark_agree
#print axioms TargetWardExponential.mark_power
