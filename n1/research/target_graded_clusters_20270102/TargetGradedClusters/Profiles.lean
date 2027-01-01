import TargetGradedClusters.Box

/-! The four coordinates of each position are kept together. The local chart is fixed before the centers move. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
variable {n : ℕ} (a : Chart (4*n)) {δ : ℝ} (b : 0 < δ)

def Tests (m : ℕ) (u : Fin n → Test 4) (w : Fin n → ℝ) : Prop :=
  ∀ i, tsupport ⇑(u i) ⊆ closedCube 4 (positionBlock a i) ∧
    ∀ k : ℕ, k ≤ m → ∀ y, ‖iteratedFDeriv ℝ k ⇑(u i) y‖ ≤ w i

def prof (ν : Fin (4*n) → ℤ) (i : Fin n) : Test 4 :=
  mode (positionBlock a i) b (positionBlock ν i)

def ProductOf (u : Fin n → Test 4) (f : Test (4*n)) : Prop :=
  ∀ x, f x = ∏ i, u i (positionBlock x i)

theorem product_modes (ν : Fin (4*n) → ℤ) : ProductOf (prof a b ν) (mode a b ν) := by
  intro x
  exact cutoffMode_position_factor a δ ν x

theorem profile_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ν : Fin (4*n) → ℤ,
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ Tests a m (prof a b ν) w ∧
      (∏ i, w i) = D * ((radius ν:ℝ)+1)^(n*m) := by
  choose C hc q using fun i : Fin n => cutoffMode_deriv_bounds (positionBlock a i) δ b m
  refine ⟨∏ i, C i,Finset.prod_nonneg fun i _ => hc i,?_⟩
  intro ν
  refine ⟨fun i => C i * ((radius ν:ℝ)+1)^m,fun i => mul_nonneg (hc i) (by positivity),?_,?_⟩
  · intro i
    constructor
    · refine closure_minimal ?_ (compact_closedCube _).isClosed
      intro x hx
      by_contra l
      apply hx
      rw [prof,mode_apply,cutoffMode,jointCutoff_zero_outside _ δ b _ l,zero_mul]
    intro k hk y
    refine (q i k hk (positionBlock ν i) y).trans ?_
    have hn : (radius (positionBlock ν i):ℝ) ≤ radius ν := by
      exact_mod_cast positionBlock_radius_le ν i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_left hn _) m) (hc i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul,Nat.mul_comm m n]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.Tests
#print axioms TargetGradedClusters.prof
#print axioms TargetGradedClusters.ProductOf
#print axioms TargetGradedClusters.product_modes
#print axioms TargetGradedClusters.profile_bound
