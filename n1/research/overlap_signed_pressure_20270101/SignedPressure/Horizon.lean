import PressureRatio.Histories

/-! Control the depth at every point of bounded cost to the left of the rightmost strip. We increase the endpoint threshold by an arbitrary fixed amount, including when the budget vanishes. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory
namespace SignedPressure

open SlopeSelection PressureRatio
variable {w : Window} {Y : ℕ → ℕ → Sample w} {d K : ℕ} {a : Sample w} {n : ℕ} {W ε R : ℝ}

theorem low_cost (b : Cheap a W ε) (t : History a W ε n)
    (p : threshold w n ≤ W) {x : ℝ} (hx : x ∈ Icc w.l (w.r-w.c)) (k : a.G x ≤ W) :
    a.u x ≤ (1/2 : ℝ)^n * W + 2*ε := by
  obtain ⟨y,hy,h⟩ := below_average (by linarith [w.width] : w.r-w.c < w.r) t.cont t.cost
  rw [sub_sub_cancel] at h
  have c := (show t.H y ≤ threshold w n from h).trans p
  have y' := horizon_sub w hy
  have le := hx.2.trans hy.1
  have cmp := b x ⟨hx.1,le.trans y'.2⟩ y y' le k ((t.guard y hy).trans c)
  have z : 0 ≤ ∫ q in x..y, clip (a.g q) :=
    intervalIntegral.integral_nonneg le (fun _ _ => clip_nonneg _)
  linarith [t.residual y hy c]

theorem inside (s : Fading Y d K) (small : Vanishes (Bad Y))
    (r : 0 ≤ R) (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ x ∈ Icc w.l (w.r-w.c),
      (Y i N).G x ≤ R → (Y i N).u x ≤ ε := by
  have p : 0 < ε/3 := by positivity
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have t : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * (threshold w n + R)) atTop (𝓝 0) := by
    simpa only [mul_add,Pi.add_def,zero_mul,add_zero] using (shrink w).add (q.mul_const R)
  obtain ⟨n,h⟩ := (t.eventually (gt_mem_nhds p)).exists
  let W := threshold w n + R
  filter_upwards [tail_histories s small W p n,eventually_cheap small W p] with i a b
  filter_upwards [a,b] with N T k
  obtain ⟨hist⟩ := T
  intro x hx z
  have u := low_cost k hist (le_add_of_nonneg_right r) hx
    (z.trans (le_add_of_nonneg_left (threshold_pos w n)))
  unfold W at u
  linarith

end SignedPressure

#print axioms SignedPressure.low_cost
#print axioms SignedPressure.inside
