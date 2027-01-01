import TargetGradedClusters.Degree

/-! The degree identity for powers uses only evenness of the base. No sign is discarded. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def power (F : Table J) : ℕ → Table J
  | 0 => unitTable
  | n+1 => conv p F (power F n)

omit [LinearOrder J] in
theorem pure_deg {F : Table J} (h : Pure p F) : Pure p (deg F) := by
  intro s hs
  exact h s (fun h' => hs (by simp [deg,h']))

theorem pure_center {F : Table J} (h : Pure p F) : Pure p (F - unitTable) := by
  intro s hs
  by_cases e : s = ∅
  · simp [parity,e]
  exact h s (fun h' => hs (by simp [unitTable,e,h']))

theorem deg_power {F : Table J} (h : Pure p F) (n : ℕ) :
    deg (power p F (n+1)) = ((n:ℂ)+1) • conv p (power p F n) (deg F) := by
  induction n with
  | zero => simp [power,conv_unit,unit_conv]
  | succ n ih =>
    rw [power,deg_conv,ih,conv_smul,← conv_assoc,
      ← conv_swap p _ _ (pure_deg p h),← show power p F (n+1) = conv p F (power p F n) from rfl,Nat.cast_succ]
    module

theorem power_zeros (F : Table J) (e : F ∅ = 0) (n : ℕ) (s : Finset J) (h : s.card < n) :
    power p F n s = 0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [power,conv]
    refine sum_eq_zero fun t ht => ?_
    rcases t.eq_empty_or_nonempty with rfl|ht'
    · simp [e]
    have := Finset.card_pos.mpr ht'
    have := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
    rw [ih _ (by omega),mul_zero]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.power
#print axioms TargetGradedClusters.pure_deg
#print axioms TargetGradedClusters.pure_center
#print axioms TargetGradedClusters.deg_power
#print axioms TargetGradedClusters.power_zeros
