import ObserverDiagonal

/-! The estimates on the rooted mark arrays are analytic inputs.
These are the discrete summations used for the connected coefficients. -/

noncomputable section
open Finset
namespace XuGap.ObserverRank
set_option maxHeartbeats 800000

theorem rooted_bound (t : ℕ) (A B R : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hfinal : A t ≤ b*R t) (hB : ∀ s < t, 0 ≤ B s)
    (hR : ∀ s < t, (B s+1)*R (s+1) ≤ R s)
    (hstep : ∀ s < t, A s ≤ B s*A (s+1) + b*R (s+1)) :
    ∀ s ≤ t, A s ≤ b*R s := by
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self => exact hfinal
  | of_succ s hs ih =>
    have h := (hstep s hs).trans (add_le_add
      (mul_le_mul_of_nonneg_left ih (hB s hs)) le_rfl)
    linarith [mul_le_mul_of_nonneg_left (hR s hs) hb]

theorem extensive (t : ℕ) (U V : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hV : 0 ≤ V 0) (ht : V t = 1)
    (hr : ∀ s < t, 2*V s ≤ V (s+1))
    (hu : ∀ s < t, U s ≤ b*V s) : ∑ s ∈ range t, U s ≤ b := by
  calc
    _ ≤ ∑ s ∈ range t, (b*V (s+1)-b*V s) := by
      refine sum_le_sum fun s hs => ?_
      have h := mem_range.mp hs
      linarith [hu s h,mul_le_mul_of_nonneg_left (hr s h) hb]
    _ = b*V t-b*V 0 := sum_range_sub (fun s => b*V s) t
    _ ≤ b := by rw [ht]; linarith [mul_nonneg hb hV]

theorem local_sum (t : ℕ) (A F : ℕ → ℝ) (h0 : 0 ≤ A 0)
    (hstep : ∀ s < t, A s ≤ A (s+1)/2 + F s) :
    ∑ s ∈ range t, A s ≤ A t + 2*∑ s ∈ range t, F s := by
  have h : ∑ s ∈ range t, A s ≤
      ∑ s ∈ range t, ((A (s+1)-A s) + 2*F s) := by
    refine sum_le_sum fun s hs => ?_
    linarith [hstep s (mem_range.mp hs)]
  rw [sum_add_distrib,sum_range_sub,← mul_sum] at h
  linarith

theorem crossed_pairs {ι : Type*} [Fintype ι] (f g : ι → ι → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hf : ∀ i j, ‖f i j‖ ≤ a)
    (hg : ∑ i, ∑ j, ‖g i j‖ ≤ b) :
    ∑ i, ∑ j, ‖f i j * g i j‖ ≤ a*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg ha)
  simp only [mul_sum,norm_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hf i j) (norm_nonneg _)

#print axioms XuGap.ObserverRank.rooted_bound
#print axioms XuGap.ObserverRank.extensive
#print axioms XuGap.ObserverRank.local_sum
#print axioms XuGap.ObserverRank.crossed_pairs

end XuGap.ObserverRank
