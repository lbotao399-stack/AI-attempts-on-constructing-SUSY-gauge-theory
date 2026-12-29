import ShiftForm

noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000


open Finset
open scoped InnerProductSpace
variable {ι α β E : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Combine a near-diagonal estimate with a second, decaying bound. -/
theorem split_energy (S : ι → E) (a b : ι → ℝ) (l r : ι → ι → ℝ) (D R : ℝ)
    (al : ∀ i, 0 ≤ a i) (bl : ∀ i, 0 ≤ b i)
    (ls : ∀ i j, l i j = l j i) (rs : ∀ i j, r i j = r j i)
    (lc : ∀ i, ∑ j, l i j ≤ D) (rc : ∀ i, ∑ j, r i j ≤ R)
    (cross : ∀ i j, 2 * ⟪S i,S j⟫_ℝ ≤
      l i j * (a i + a j) + r i j * (b i + b j)) :
    ‖∑ i, S i‖^2 ≤ D * (∑ i, a i) + R * (∑ i, b i) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => cross i j
  simp only [←mul_sum, sum_add_distrib] at h
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  linarith [weight_sum l a D ls lc al, weight_sum r b R rs rc bl]

theorem by_root (c : ι → α → ℝ) (x : α → ℝ) {δ : ℝ}
    (atoms : ∀ a, ∑ i, c i a ^ 2 ≤ δ ^ 2) :
    (∑ i, ∑ a, x a ^ 2 * c i a ^ 2) ≤ δ^2 * ∑ a, x a ^ 2 := by
  rw [sum_comm,mul_comm, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (atoms a) (sq_nonneg _)

theorem by_scale (c : ι → α → ℝ) (x : α → ℝ)
    (budget : ∑ i, ∑ a, c i a ^ 2 ≤ 1) :
    ∑ i, (∑ a, c i a ^ 2) * (∑ a, x a ^ 2) ≤ ∑ a, x a ^ 2 := by
  rw [←sum_mul]
  exact mul_le_of_le_one_left (by positivity) budget

theorem synthesis (F : ι → α → E) (c : ι → α → ℝ) (x : α → ℝ)
    (l r : ι → ι → ℝ) (D R δ : ℝ)
    (hd : 0 ≤ D) (hr : 0 ≤ R)
    (ls : ∀ i j, l i j = l j i) (rs : ∀ i j, r i j = r j i)
    (lc : ∀ i, ∑ j, l i j ≤ D) (rc : ∀ i, ∑ j, r i j ≤ R)
    (same : ∀ i a b, a ≠ b → ⟪F i a,F i b⟫_ℝ = 0)
    (size : ∀ i a, ‖F i a‖ ≤ c i a)
    (price : ∀ i j, (l i j = 1 ∧ r i j = 0) ∨
      (l i j = 0 ∧ 0 ≤ r i j ∧ ∀ a b, |⟪F i a,F j b⟫_ℝ| ≤ r i j*c i a*c j b))
    (atoms : ∀ a, ∑ i, c i a ^ 2 ≤ δ ^ 2)
    (budget : ∑ i, ∑ a, c i a ^ 2 ≤ 1) :
    ‖∑ a, x a • ∑ i, F i a‖^2 ≤ (D * δ^2 + R) * ∑ a, x a ^ 2 := by
  let S (i : ι) := ∑ a, x a • F i a
  let a (i : ι) := ∑ u, x u ^ 2 * c i u ^ 2
  let b (i : ι) := (∑ u, c i u ^ 2) * (∑ u, x u ^ 2)
  have bound (i j : ι) : 2 * ⟪S i,S j⟫_ℝ ≤
      l i j * (a i + a j) + r i j * (b i + b j) := by
    rcases price i j with h|h
    · rw [h.1,h.2,one_mul,zero_mul,add_zero]
      exact (short_cells _ _).trans (add_le_add
        (cell_energy _ _ _ (same i) (size i)) (cell_energy _ _ _ (same j) (size j)))
    rw [h.1,zero_mul,zero_add]
    exact far_cells _ _ _ _ _ _ h.2.1 h.2.2
  have A : ∀ i, 0 ≤ a i := by intro; unfold a; positivity
  have B : ∀ i, 0 ≤ b i := by intro; unfold b; positivity
  simp only [Finset.smul_sum]
  rw [sum_comm, add_mul, mul_assoc]
  exact (split_energy S a b l r D R A B ls rs lc rc bound).trans (add_le_add
    (mul_le_mul_of_nonneg_left (by_root c x atoms) hd)
    (mul_le_mul_of_nonneg_left (by_scale c x budget) hr))

#print axioms Overlap.Conditional.split_energy
#print axioms Overlap.Conditional.by_root
#print axioms Overlap.Conditional.by_scale
#print axioms Overlap.Conditional.synthesis

end Overlap.Conditional
