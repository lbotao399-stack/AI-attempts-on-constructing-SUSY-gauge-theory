import TargetLocalNoise.Ball

/-! A common density can have order-one derivatives. Large noise is charged only once, with total degree at most six. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem positive_budget {M r s d : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    0 ≤ budget M r s d := by
  have e := loss_pos hd
  unfold budget
  positivity

theorem large {M r s d : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hd : 1 ≤ d)
    {k : ℕ} (hk : k ≤ 6) : 720 * M * (1+d)^k ≤ budget M r s d := by
  have hn := zero_le_one.trans hd
  have p : (1+d)^k ≤ 2 * loss d := by
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+d) hk).trans ?_
    rw [show 6 = 5+1 from rfl, pow_succ,loss]
    nlinarith [mul_le_mul_of_nonneg_right (show 1+d ≤ 2*d by linarith)
      (show 0 ≤ (1+d)^5 by positivity)]
  unfold budget
  linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ 720*M by positivity),
    mul_nonneg hm (loss_pos hn),mul_nonneg hm (sq_nonneg s),
    mul_nonneg hm (pow_nonneg hr 3)]

theorem envelope_at {F : X → Y} {A : E → X} {M r s d : ℝ} {z : E}
    (hf : Outer F (A z) M) (ha : Inner A z r d)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {i j : ℕ} (hk : i+j ≤ 6)
    (hu : ‖iteratedFDeriv ℝ j (F ∘ A) z‖ ≤ budget M r s d) :
    (1+d)^i * ‖iteratedFDeriv ℝ j (F ∘ A) z‖ ≤ 2^i * budget M r s d := by
  have hm := (norm_nonneg _).trans (hf.2 0 (by decide))
  rcases le_total d 1 with hs|hs
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) i)
      hu (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (coarse hf ha hd hr'
    (k:=j) (by omega)) (show 0 ≤ (1+d)^i by positivity)).trans ?_
  rw [mul_left_comm,← pow_add]
  exact (large hm hr hs hk).trans (le_mul_of_one_le_left (positive_budget hm hr hd)
    (one_le_pow₀ (by norm_num)))

theorem envelope {F : X → Y} {A : E → X} {M r s d : ℝ}
    (h : Sample F A M r d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {i j : ℕ} (hk : i+j ≤ 6) (z : E) (hz : ‖z‖ ≤ 1)
    (hu : ‖iteratedFDeriv ℝ j (F ∘ A) z‖ ≤ budget M r s d) :
    (1+d)^i * ‖iteratedFDeriv ℝ j (F ∘ A) z‖ ≤ 2^i * budget M r s d := by
  exact envelope_at (h.outer z hz) (h.inner z hz) ((norm_nonneg _).trans h.start)
    hr hr' hk hu

end
end TargetLocalNoise

#print axioms TargetLocalNoise.positive_budget
#print axioms TargetLocalNoise.large
#print axioms TargetLocalNoise.envelope_at
#print axioms TargetLocalNoise.envelope
