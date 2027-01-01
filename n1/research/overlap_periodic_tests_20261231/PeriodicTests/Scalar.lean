import PeriodicTests.Readings

/-! Algebra of scalar bounds in the original order of limits. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

def Budget (z : ℕ → ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖z i N‖ ≤ C

theorem budget_zero : Budget (fun _ _ => 0) :=
  ⟨0, Eventually.of_forall fun _ => Eventually.of_forall fun _ => (norm_zero : ‖(0 : ℂ)‖ = 0).le⟩

theorem budget_add {x y} (hx : Budget x) (hy : Budget y) : Budget (fun i N => x i N + y i N) := by
  obtain ⟨C, hx⟩ := hx
  obtain ⟨D, hy⟩ := hy
  refine ⟨C + D, ?_⟩
  filter_upwards [hx, hy] with i xi yi
  filter_upwards [xi, yi] with N xn yn
  exact (norm_add_le _ _).trans (add_le_add xn yn)

theorem budget_mul (c : ℂ) {x} (h : Budget x) : Budget (fun i N => c * x i N) := by
  obtain ⟨C, h⟩ := h
  refine ⟨‖c‖ * C, ?_⟩
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hN
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)

theorem budget_sum {J : Type*} [Fintype J] {x : J → ℕ → ℕ → ℂ} (h : ∀ j, Budget (x j)) :
    Budget (fun i N => ∑ j, x j i N) := by
  classical
  suffices ∀ s : Finset J, Budget (fun i N => ∑ j ∈ s, x j i N) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using budget_zero
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    exact budget_add (h j) ih

theorem three_bounds {z : ℕ → ℕ → ℂ}
    (h : ∀ c ∈ ({1, Complex.I, -(1 + Complex.I)} : Set ℂ),
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, (c * z i N).re ≤ C) : Budget z := by
  obtain ⟨A, ha⟩ := h 1 (by simp)
  obtain ⟨B, hb⟩ := h Complex.I (by simp)
  obtain ⟨C, hc⟩ := h (-(1 + Complex.I)) (by simp)
  refine ⟨2 * (|A| + |B| + |C|), ?_⟩
  filter_upwards [ha, hb, hc] with i a b c
  filter_upwards [a, b, c] with N a b c
  simp [Complex.mul_re] at a b c
  rw [two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩))
  all_goals linarith [le_abs_self A, le_abs_self B, le_abs_self C, abs_nonneg A, abs_nonneg B, abs_nonneg C]

end PeriodicTests

#print axioms PeriodicTests.budget_zero
#print axioms PeriodicTests.budget_add
#print axioms PeriodicTests.budget_mul
#print axioms PeriodicTests.budget_sum
#print axioms PeriodicTests.three_bounds
