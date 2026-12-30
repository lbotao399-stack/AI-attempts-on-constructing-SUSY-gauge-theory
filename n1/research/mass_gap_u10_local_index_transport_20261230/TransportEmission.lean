import XuGap.TransportDepth

/-! Charge the new scalar once at its emitting scale. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {ι : Type*}


theorem charge_each {H : Finset ι} {U S : ℕ → ι → ℝ} {r M : ℝ}
    (h₁ : r ≤ 1) (hu : ∀ j i, 0 ≤ U j i)
    (h : ∀ j i, U (j+1) i + S j i ≤ r * U j i)
    (hb : ∀ i ∈ H, U 0 i ≤ M) (n : ℕ) :
    (∑ i ∈ H, U n i) + (∑ j ∈ Finset.range n, ∑ i ∈ H, S j i) ≤
       (H.card:ℝ) * M := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  induction n with
  | zero => simpa using hb i hi
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h' := (h n i).trans (mul_le_of_le_one_left (hu n i) h₁)
    linarith

#print axioms XuGap.LocalIndex.charge_each

end XuGap.LocalIndex
end
