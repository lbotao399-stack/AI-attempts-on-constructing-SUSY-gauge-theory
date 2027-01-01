import TargetWardExponential.Subwords

/-! Nonzero blocks in the exponential consume at least two positions. This gives a half-length cutoff and leaves the triangle on all singleton readings unchanged. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {L M S : Finset J} {A B : J → Table J} {b c u Z : Table J}
def Clustered (u : Table J) := ∀ s : Finset J, s.card < 2 → u s = 0

omit [LinearOrder J] in
theorem cluster_empty (a : Clustered u) : u ∅ = 0 := a _ (by simp)

omit [LinearOrder J] in
theorem clustered_neg (a : Clustered u) : Clustered (-u) :=
  fun s h => by simp [a s h]

theorem pair_count (a : Clustered u) (n : ℕ) (s : Finset J) (v : s.card < 2*n) :
    power p u n s = 0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [power,conv]
    apply sum_eq_zero
    intro b hb
    by_cases e : b.card < 2
    · rw [a _ e,mul_zero,zero_mul]
    have := card_sdiff_add_card_eq_card (mem_powerset.mp hb)
    rw [ih _ (by omega),mul_zero]

theorem half (a : Clustered u) (s : Finset J) (n : ℕ) (v : s.card / 2 ≤ n) :
    poly p u n s = poly p u (s.card / 2) s := by
  induction n, v using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [poly,Pi.add_apply,Pi.smul_apply,pair_count p a _ s (by omega),
      smul_zero,add_zero,ih]

theorem small_word [Fintype J] (Z : Table J) (a : Clustered u) (s : Finset J)
    (h : s.card < 2) : changeBy p u Z s = Z s := by
  have b : Agree s (expTable p (-u)) unitTable := by
    intro t i
    have l : t.card < 2 := lt_of_le_of_lt (card_le_card i) h
    rw [expTable,half p (clustered_neg a) t _ (by omega),
      show t.card / 2 = 0 by omega,poly]
  rw [changeBy,mul_agree p b (H:=Z) (K:=Z) (fun _ _ => rfl) s (Subset.refl s),
    unit_conv]

end
end TargetWardExponential

#print axioms TargetWardExponential.Clustered
#print axioms TargetWardExponential.cluster_empty
#print axioms TargetWardExponential.clustered_neg
#print axioms TargetWardExponential.pair_count
#print axioms TargetWardExponential.half
#print axioms TargetWardExponential.small_word
