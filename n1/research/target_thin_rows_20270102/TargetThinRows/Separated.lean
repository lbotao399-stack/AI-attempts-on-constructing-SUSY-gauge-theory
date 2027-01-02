import TargetThinRows.Damping

/-! The state records all mixed descendants of a distinguished insertion, including scalar outputs. A forced term is allowed at every step. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

structure Mixed (n : ℕ) (profile signal : ℕ → ℝ) (C p d : ℝ) where
  value : ℕ → ℝ
  factor : ℕ → ℝ
  distance : ℕ → ℝ
  start : value n = 0
  positive : ∀ s < n, 0 ≤ factor s
  unit : ∀ s < n, 1 ≤ distance s
  grows : ∀ s < n, (s:ℝ) ≤ distance s
  budget : ∀ s < n, factor s * (1 + profile (s+1)) ≤ discount C p d (distance s)
  descend : ∀ s < n, value s ≤ factor s * (value (s+1) + signal (s+1))

theorem discounted_step {k a f v b z : ℝ} (hk : 0 ≤ k) (ha : 1 ≤ a) (hf : 0 ≤ f)
    (hz : 0 ≤ z) (hv : v ≤ a*z) (hb : b ≤ z*f) :
    k * (v+b) ≤ (k * (1+f)) * a * z := by
  have h : z*f ≤ a*(z*f) := le_mul_of_one_le_left (mul_nonneg hz hf) ha
  refine (mul_le_mul_of_nonneg_left (add_le_add hv (hb.trans h)) hk).trans_eq ?_
  ring

theorem all_mixed {C p d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} {f x : ℕ → ℝ} (M : Mixed n f x C p d)
      {z : ℝ}, 0 ≤ z → (∀ s ≤ n, 0 ≤ f s) → (∀ s ≤ n, x s ≤ z * f s) →
      M.value 0 ≤ D*z := by
  obtain ⟨m,B,b,h,h'⟩ := damping (C := C) (p := p) hd
  refine ⟨reserve B m 0,zero_le_one.trans (reserve_ge b _ _),?_⟩
  intro n f x M z hz hf hx
  suffices g : ∀ s ≤ n, M.value s ≤ reserve B m s * z from g 0 (Nat.zero_le _)
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self =>
    rw [M.start]
    exact mul_nonneg (zero_le_one.trans (reserve_ge b _ _)) hz
  | of_succ s lt ih =>
    have B₀ := (M.budget s lt).trans (h _ (M.unit s lt))
    have B₁ : m ≤ s → M.factor s * (1 + f (s+1)) ≤ 1 := fun ms =>
      (M.budget s lt).trans (h' _ ((Nat.cast_le.mpr ms).trans (M.grows s lt)))
    refine (M.descend s lt).trans
      ((discounted_step (M.positive _ lt) (reserve_ge b _ _) (hf _ lt) hz ih (hx _ lt)).trans ?_)
    exact mul_le_mul_of_nonneg_right (reserve_step b B₀ B₁) hz

end
end TargetThinRows

#print axioms TargetThinRows.Mixed
#print axioms TargetThinRows.discounted_step
#print axioms TargetThinRows.all_mixed
