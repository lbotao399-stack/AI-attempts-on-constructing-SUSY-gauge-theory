import ChargeLimit.DiskJetSeries

/-! Extrapolate a polynomial across an integer gap. The estimate is exponential even if the gap is as long as the sample block. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open DiskJet (Region coefficient)
variable {n m k j : ℕ} {A B M : ℝ} {x : ℂ} {f g : ℂ → ℂ}

theorem backward (hz : (fwdDiff 1)^[n] f = 0) (ha : 0 ≤ A)
    (h : ∀ j : ℕ, j < n → ‖f (x + m + j)‖ ≤ A) :
    ‖f x‖ ≤ 4^n * 2^m * A := by
  induction n generalizing f x A m with
  | zero =>
    have he : f = 0 := hz
    rw [he,Pi.zero_apply,norm_zero]
    positivity
  | succ n ih =>
    induction m generalizing x with
    | zero =>
      have hb := h 0 (Nat.zero_lt_succ n)
      rw [Nat.cast_zero,add_zero,add_zero] at hb
      exact hb.trans (le_mul_of_one_le_left ha (by
        rw [pow_zero,mul_one]; exact one_le_pow₀ (by norm_num)))
    | succ m hm =>
      have hl := hm (x:=x+1) (fun j hj => by
        simpa only [Nat.cast_succ,add_assoc,add_comm 1 (m:ℂ)] using h j hj)
      have ht : (fwdDiff 1)^[n] (fwdDiff 1 f) = 0 := by
        rwa [Function.iterate_succ_apply] at hz
      have hu : ∀ j : ℕ, j < n → ‖fwdDiff 1 f (x + (m+1:ℕ) + j)‖ ≤ 2*A := by
        intro j hj
        have hh := h (j+1) (by omega)
        rw [Nat.cast_succ j,← add_assoc] at hh
        rw [two_mul]
        exact (norm_sub_le _ _).trans (add_le_add hh (h j (by omega)))
      have hr := ih ht (by positivity : 0 ≤ 2*A) hu
      have hs : ‖f x - f (x+1)‖ = ‖fwdDiff 1 f x‖ := norm_sub_rev _ _
      refine (norm_le_norm_sub_add (f x) (f (x+1))).trans ?_
      rw [hs]
      exact (add_le_add hr hl).trans_eq (by rw [pow_succ,pow_succ]; ring)

end ChargeLimit.Bulk
