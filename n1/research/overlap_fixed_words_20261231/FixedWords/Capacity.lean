import LatticeDag.Ordered.Large

/-! A fixed word can use its own cutoff. Bounds are uniform after that cutoff. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

variable {tr : Trajectory} {D : Notes tr}

/-- The cell bound after fixing the word. No assertion about a common cutoff. -/
def EachFilling (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ → ∃ (K : ℝ) (r : ℕ), 1 ≤ K ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) → ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w → ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K ^ (2 * H) ^ 4

/-- Count cells once, regardless of their occupancy. See LatticeDag.Checks.BoundsModel. -/
theorem grid_count (H : ℕ) : (grid H).card = (2 * H) ^ 4 := by
  have : (2 * (H : ℤ)).toNat = 2 * H := by omega
  simp [grid, box, this]

/-- This works for a possibly signed majorant constant. -/
theorem price {b : ℝ} {p : Mark → ℝ} (hb : 1 ≤ b) : ∀ w : Word,
    (∀ x ∈ w, |p x| ≤ b) → |(w.map p).prod| ≤ b ^ w.length
  | [], _ => by simp
  | x :: w, h => by
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h x List.mem_cons_self) (price hb _ fun y h' => h y (List.mem_cons_of_mem x h'))
      (abs_nonneg _) (by linarith)

theorem capacity {A : Finset Label} {k r H : ℕ} {δ ℓ : ℝ} {w : Word}
    (hw : Filled A k r δ ℓ δ (grid H) w) (c : ℝ) :
    (w.map fun p => c * (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) p.2).prod ≤
      (max 1 |c| ^ k) ^ (2 * H) ^ 4 := by
  have hlen := Ordered.Filled.length_le hw
  rw [grid_count, Nat.mul_comm] at hlen
  rw [← pow_mul]
  refine (le_abs_self _).trans <| (price (le_max_left 1 |c|) _ ?_).trans
    (pow_le_pow_right₀ (le_max_left 1 |c|) hlen)
  intro p hp
  rw [abs_mul, abs_of_nonneg (apply_nonneg _ _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (le_max_right _ _)
  have t : ∀ j ∈ Finset.range (r + 1), SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1 :=
    fun j hj => Ordered.Filled.norm hw p hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact Seminorm.finset_sup_apply_le zero_le_one t

end FixedWords

#print axioms FixedWords.grid_count
#print axioms FixedWords.price
#print axioms FixedWords.capacity
