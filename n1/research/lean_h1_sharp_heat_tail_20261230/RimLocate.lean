import RimSchedule

/-!
# Cover every sufficiently late time without monotonicity of the rates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem late {A : ℕ → ℝ} (ha : ∀ n : ℕ, (n:ℝ)+1 ≤ A n) (K : ℕ) :
    ∀ᶠ t in atTop, ∃ n ≥ K, A n ≤ t ∧ t < A (n+1) := by
  classical
  filter_upwards [eventually_ge_atTop (A K)] with t ht
  have E : ∃ m : ℕ, t < A (K+m) := by
    obtain ⟨m,h⟩ := exists_nat_gt t
    refine ⟨m, lt_of_lt_of_le ?_ (ha (K+m))⟩
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  obtain ⟨j,hj⟩ : ∃ j, Nat.find E = j+1 := by
    cases a : Nat.find E with
    | zero =>
      have g := Nat.find_spec E
      rw [a,add_zero] at g
      exact False.elim ((not_lt.mpr ht) g)
    | succ j => exact ⟨j,rfl⟩
  refine ⟨K+j,Nat.le_add_right _ _,?_,?_⟩
  · exact not_lt.mp (Nat.find_min E (show j < Nat.find E by rw [hj];omega))
  · have g := Nat.find_spec E
    rw [hj,← Nat.add_assoc] at g
    exact g

theorem dominate {r : ℕ → ℝ → ℝ} {A : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ n : ℕ, (n:ℝ)+1 ≤ A n)
    (hr : ∀ (n : ℕ) (t : ℝ), A n ≤ t → ∀ k : ℕ, k ≤ n → ((n:ℝ)+1)*|r k t| < barrier (n+1))
    (hg : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t < A (n+1) → barrier (n+1) ≤ g t) :
    ∀ k : ℕ, ∀ c : ℝ, ∀ᶠ t in atTop, c * |r k t| < g t := by
  intro k c
  obtain ⟨N,hN⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop 0, late ha (max N k)] with t ht h
  obtain ⟨n,hn,a,b⟩ := h
  have u : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
  have v : c ≤ (n:ℝ)+1 := by linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right v (abs_nonneg _))
    ((hr n t a k (le_trans (le_max_right _ _) hn)).trans_le (hg n t ht b))

#print axioms GoT.SlowEdge.late
#print axioms GoT.SlowEdge.dominate
end GoT.SlowEdge
