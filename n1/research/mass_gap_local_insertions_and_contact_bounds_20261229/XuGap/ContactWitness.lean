import Mathlib

/-!
Exponents in eighths of one power of the cutoff spacing.  A counted path
has base cost 4. A ray target costs 2. A remaining inverse squared
macroscopic width pays 16. The proof of the endpoint test is external.
-/
namespace XuGap.ContactWitness

/-- Exact trade between cell volume and the number of possible ray targets. -/
theorem leaf_bound (h A : ℝ) (hh : 0 < h) (hA : 0 ≤ A) :
    min (h ^ 4) A / h ^ 2 ≤ Real.sqrt A := by
  apply (div_le_iff₀ (pow_pos hh 2)).2
  rcases le_total (h ^ 2) (Real.sqrt A) with hs | hs
  · exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg h)])
  · exact (min_le_right _ _).trans (by
      have g := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg A)
      rw [Real.mul_self_sqrt hA] at g
      exact g)

/-- A two-cycle containing a ray costs at most one ray target. -/
theorem short_cycle (turns : ℕ) (h : turns ≤ 1) : 6 + 2 * turns ≤ 8 := by omega

/-- On longer cycles with any ray, at least one of the remaining b-2
widths is macroscopic. At most two macroscopic widths were removed. -/
theorem long_cycle (b rays wide : ℕ) (len : 3 ≤ b)
    (positive : 3 ≤ b → 0 < rays → 0 < wide) (widths : rays ≤ wide + 2) :
    4 * b + 2 * rays ≤ 4 * b + 16 * wide := by
  by_cases g : 0 < rays
  · have := positive len g
    omega
  · omega

/-- For a mixed two-cycle of a clover and a ray, leave the clover site
free. Its bounded width ratio with the ray prevents a loss. -/
theorem wide_pair (h k C : ℝ) (hk : 0 < k) (hh : 0 < h) (hc : h ≤ C * k) :
    h ^ 4 / (h ^ 2 * k ^ 2) ≤ C ^ 2 := by
  have p : 0 ≤ C * k := hh.le.trans hc
  have r : h ^ 2 ≤ (C * k) ^ 2 := pow_le_pow_left₀ hh.le hc 2
  apply (div_le_iff₀ (by positivity : 0 < h ^ 2 * k ^ 2)).2
  calc
    _ = h ^ 2 * h ^ 2 := by ring
    _ ≤ h ^ 2 * (C * k) ^ 2 := mul_le_mul_of_nonneg_left r (sq_nonneg h)
    _ = _ := by ring

/-- Sum path counts over the leaves and the cycles. -/
theorem component_sum {ι : Type*} (C : Finset ι) (f p : ι → ℕ)
    (h : ∀ i ∈ C, 3 * f i ≤ p i) : 3 * ∑ i ∈ C, f i ≤ ∑ i ∈ C, p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- The two complementary positive readings together contain two copies
of every centered path, and one side contains both copies of each
assigned path. An ordinary assignment gives another whole power. -/
theorem paired_credit (a b q r : ℕ) :
    3 * (2 * a + 2 * q + 2 * r) + 12 * (2 * q) + 20 * (2 * r) + 3 * (2 * b) =
      2 * (3 * (a + b) + 15 * q + 23 * r) := by ring

/-- Centered or assigned, a designated ordinary path gets at least 3. -/
theorem restriction_credit (a b q r eq ord : ℕ) (he : eq ≤ q) (ho : ord ≤ a + b + r) :
    15 * eq + 3 * ord ≤ 3 * (a + b) + 15 * q + 23 * r := by omega

/-- The fixed-position estimates and the sum over the root cost these
powers of the reciprocal spacing, before the ordinary-hit gain. -/
def price (k : ℕ) : ℕ :=
  4 * (k + 1) + 8 * (4 - 2 * k)

theorem prices : (price 0, price 1, price 2, price 3) = (36, 24, 12, 16) := by
  norm_num [price]

/-- A margin in eighths for every triple with one remaining equation
and one remaining ordinary designation, or two equations, or six ordinary. -/
theorem triple (e u j : ℕ)
    (paid : (1 ≤ e ∧ 1 ≤ u) ∨ 2 ≤ e ∨ 6 ≤ u ∨ (1 ≤ j ∧ (1 ≤ e ∨ 3 ≤ u)) ∨ 3 ≤ j) :
    price 3 < 15 * e + 3 * u + 8 * j := by unfold price; omega

theorem double (e u j : ℕ)
    (paid : 1 ≤ e ∨ 5 ≤ u ∨ (1 ≤ j ∧ 2 ≤ u) ∨ 2 ≤ j) :
    price 2 < 15 * e + 3 * u + 8 * j := by unfold price; omega

/-- Uniform condition for all zero-, one-, two- and three-hit assignments.
Only designated paths are counted. Other labels may also be consumed. -/
def sufficient (e u : ℕ) : Prop :=
  13 ≤ 5 * e + u ∧ 9 ≤ 5 * (e - 1) + u ∧ 6 ≤ 5 * (e - 3) + u

theorem all_hits (k j e u er ur : ℕ) (hk : k ≤ 3) (hj : j ≤ k)
    (he : e ≤ er + (k - j)) (hu : u ≤ ur + j) (paid : sufficient e u) :
    price k < 15 * er + 3 * ur + 8 * j := by
  unfold sufficient at paid
  unfold price
  interval_cases k <;> omega

/-- The criterion is exact for this count with unrestricted spectator
labels, even though zero analytic decay cannot be inferred at equality. -/
theorem sufficient_iff (e u : ℕ) :
    sufficient e u ↔ ∀ k j er ur : ℕ, k ≤ 3 → j ≤ k →
      e ≤ er + (k - j) → u ≤ ur + j → price k < 15 * er + 3 * ur + 8 * j := by
  constructor
  · intro h k j er ur hk hj he hu
    exact all_hits k j e u er ur hk hj he hu h
  · intro h
    have h0 := h 0 0 e u (by decide) le_rfl (by omega) (by omega)
    have h1 := h 1 0 (e-1) u (by decide) (by decide) (by omega) (by omega)
    have h3 := h 3 0 (e-3) u le_rfl (by decide) (by omega) (by omega)
    unfold price at h0 h1 h3
    unfold sufficient
    omega

theorem thresholds (e u : ℕ) :
    sufficient e u ↔ 13 ≤ u ∨ (1 ≤ e ∧ 9 ≤ u) ∨ (2 ≤ e ∧ 6 ≤ u) ∨
      (4 ≤ e ∧ 1 ≤ u) ∨ 5 ≤ e := by
  unfold sufficient
  omega

end XuGap.ContactWitness
#print axioms XuGap.ContactWitness.leaf_bound
#print axioms XuGap.ContactWitness.short_cycle
#print axioms XuGap.ContactWitness.long_cycle
#print axioms XuGap.ContactWitness.wide_pair
#print axioms XuGap.ContactWitness.component_sum
#print axioms XuGap.ContactWitness.paired_credit
#print axioms XuGap.ContactWitness.restriction_credit
#print axioms XuGap.ContactWitness.price
#print axioms XuGap.ContactWitness.prices
#print axioms XuGap.ContactWitness.triple
#print axioms XuGap.ContactWitness.double
#print axioms XuGap.ContactWitness.sufficient
#print axioms XuGap.ContactWitness.all_hits
#print axioms XuGap.ContactWitness.sufficient_iff
#print axioms XuGap.ContactWitness.thresholds
