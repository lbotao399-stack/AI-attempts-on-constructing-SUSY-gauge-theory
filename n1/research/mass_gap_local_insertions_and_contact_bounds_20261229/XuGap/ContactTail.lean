import XuGap.ContactWitness

/-!
Two completion consequences.  A finite-part estimate plus a uniform
bound on true tails suffices at the one-weight endpoint.  A width-slide
bound with a divergent right side alone gives no such conclusion.
-/
namespace XuGap.ContactTail
open Filter Topology XuGap.ContactWitness

def grids (e u : ℕ) : Prop :=
  10 ≤ 4 * e + u ∧ 7 ≤ 4 * (e - 1) + u ∧ 5 ≤ 4 * (e - 3) + u

theorem grid_margin (k j e u er ur : ℕ) (hk : k ≤ 3) (hj : j ≤ k)
    (he : e ≤ er + (k - j)) (hu : u ≤ ur + j) (paid : grids e u) :
    price k < 16 * er + 4 * ur + 8 * j := by
  unfold grids at paid
  unfold price
  interval_cases k <;> omega

theorem grid_thresholds (e u : ℕ) :
    grids e u ↔ 10 ≤ u ∨ (1 ≤ e ∧ 7 ≤ u) ∨ (2 ≤ e ∧ 5 ≤ u) ∨
      (4 ≤ e ∧ 1 ≤ u) ∨ 5 ≤ e := by
  unfold grids
  omega

variable {X : Type*} [NormedAddCommGroup X]

/-- Here f may already be evaluated on arbitrarily varying shorter
unit rows.  The partial and tail bounds must be for those same rows. -/
theorem completed_limit (f : ℕ → X) (trunc : ℕ → ℕ → X)
    (tail : ℕ → ℝ) (C : ℝ)
    (t0 : Tendsto tail atTop (𝓝 0))
    (fixed : ∀ k, Tendsto (trunc k) atTop (𝓝 0))
    (bound : ∀ k, ∀ᶠ n in atTop, ‖f n - trunc k n‖ ≤ C * tail k) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have t : Tendsto (fun k => C * tail k) atTop (𝓝 0) := by
    simpa using t0.const_mul C
  obtain ⟨k, hk⟩ := (t.eventually (gt_mem_nhds (half_pos he))).exists
  have small := (Metric.tendsto_nhds.mp (fixed k)) (ε/2) (half_pos he)
  filter_upwards [small, bound k] with n hn ht
  rw [dist_zero_right] at hn ⊢
  have h : C * tail k < ε / 2 := hk
  calc
    _ ≤ ‖f n - trunc k n‖ + ‖trunc k n‖ := by
      simpa using norm_add_le (f n - trunc k n) (trunc k n)
    _ < _ := by linarith

/-- One square-summable coefficient sequence cannot produce a surviving
endpoint by saturating the Cauchy bound at every cutoff. -/
theorem critical_average (v : ℕ → ℝ) (hv : Summable (fun i => v i ^ 2))
    (q : ℕ → ℝ) (h0 : Tendsto q atTop (𝓝 0))
    (hq : ∀ n, q n ^ 2 * (n : ℝ) ≤ 1) :
    Tendsto (fun n => q n * ∑ i ∈ Finset.range n, |v i|) atTop (𝓝 0) := by
  let τ := fun k => Real.sqrt (∑' i, v (i+k) ^ 2)
  have hs : Tendsto τ atTop (𝓝 0) := by
    simpa [τ] using (tendsto_sum_nat_add (fun i => v i ^ 2)).sqrt
  apply completed_limit _ (fun k n => q n * ∑ i ∈ Finset.range k, |v i|) τ 1 hs
  · intro k
    simpa using h0.mul_const (∑ i ∈ Finset.range k, |v i|)
  · intro k
    filter_upwards [eventually_ge_atTop k] with n hkn
    rw [← mul_sub, Real.norm_eq_abs, one_mul]
    have sd : (∑ i ∈ Finset.range n, |v i|) - ∑ i ∈ Finset.range k, |v i| =
        ∑ i ∈ Finset.range (n-k), |v (i+k)| := by
      have add := Finset.sum_range_add (fun i => |v i|) k (n-k)
      rw [Nat.add_sub_of_le hkn] at add
      simp only [add_comm k] at add
      linarith
    rw [sd]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n-k))
      (fun _ => (1 : ℝ)) (fun i => |v (i+k)|)
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at cs
    have sub : Summable (fun i => v (i+k) ^ 2) := (summable_nat_add_iff k).mpr hv
    have le := sub.sum_le_tsum (Finset.range (n-k)) (fun i _ => sq_nonneg _)
    have bn : (n-k : ℕ) ≤ n := Nat.sub_le _ _
    have qn : q n ^ 2 * ((n-k : ℕ) : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bn) (sq_nonneg _)).trans (hq n)
    unfold τ
    rw [Real.le_sqrt (abs_nonneg _) (tsum_nonneg (fun i => sq_nonneg _)), sq_abs, mul_pow]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left cs (sq_nonneg (q n))
      _ = q n ^ 2 * ((n-k : ℕ) : ℝ) * (∑ i ∈ Finset.range (n-k), v (i+k) ^ 2) := by ring
      _ ≤ 1 * (∑ i ∈ Finset.range (n-k), v (i+k) ^ 2) :=
        mul_le_mul_of_nonneg_right qn (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      _ ≤ _ := by simpa using le

end XuGap.ContactTail
#print axioms XuGap.ContactTail.grids
#print axioms XuGap.ContactTail.grid_margin
#print axioms XuGap.ContactTail.grid_thresholds
#print axioms XuGap.ContactTail.completed_limit
#print axioms XuGap.ContactTail.critical_average
