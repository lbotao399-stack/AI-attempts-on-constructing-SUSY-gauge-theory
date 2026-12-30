import OsSpaceClaim

/-!
# The bounded dyadic orbit argument for contractivity before passage to the quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem bounded_dyadic (b : ℝ≥0 → ℝ) (n : ∀ t, 0 ≤ b t)
    (c : ∃ C, ∀ t, b t ≤ C) (d : ∀ t, b t ^ 2 ≤ b 0 * b (t+t)) :
    ∀ t, b t ≤ b 0 := by
  obtain ⟨C,k⟩ := c
  intro t
  by_cases z : b 0 = 0
  · have j := d t
    rw [z,zero_mul] at j
    exact (le_of_sq_le_sq (by simpa [z] using j) (n _))
  have h := lt_of_le_of_ne (n 0) (Ne.symm z)
  by_contra! m
  let δ := b t - b 0
  have a : 0 < δ := sub_pos.mpr m
  have w (s : ℝ≥0) : b s - b 0 ≤ b (s+s) - b s := by
    apply le_of_mul_le_mul_left _ h
    nlinarith [sq_nonneg (b s - b 0),d s]
  have p (j : ℕ) : ∃ s, b 0 + (j+1:ℕ) * δ ≤ b s := by
    induction j with
    | zero => exact ⟨t,by norm_num [δ]⟩
    | succ j ih =>
      obtain ⟨s,u⟩ := ih
      refine ⟨s+s,?_⟩
      push_cast at u ⊢
      have y : 0 ≤ (j:ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) a.le
      linarith [w s]
  obtain ⟨j,u⟩ := exists_nat_gt ((C - b 0) / δ)
  obtain ⟨s,z'⟩ := p j
  have x := (div_lt_iff₀ a).mp u
  push_cast at z'
  linarith [k s]

#print axioms OsReflection.bounded_dyadic
end OsReflection
