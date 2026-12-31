import ChargeLimit.FlowCharacter

/-! A positive-time multiplicative contraction is identically zero
or a decaying exponential. No continuity assumption is used. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
namespace ScalarStep
variable {s t : ℝ}

lemma additive_linear {f : ℝ → ℝ} (hb : ∀ t, 0 < t → 0 ≤ f t)
    (ha : ∀ s t, 0 < s → 0 < t → f (s+t) = f s + f t)
    (ht : 0 < t) : f t = t * f 1 := by
  have hm {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) : f r ≤ f s := by
    rcases hs.eq_or_lt with he|he
    · exact (congrArg f he).le
    have hsr := sub_pos.mpr he
    exact (le_add_of_nonneg_right (hb _ hsr)).trans_eq
      ((ha _ _ hr hsr).symm.trans (congrArg f (add_sub_cancel _ _)))
  have hn (u : ℝ) (hu : 0 < u) (n : ℕ) : f (1 + n*u) = f 1 + n*f u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,ha _ _ (by positivity) hu,ih]
      ring
  by_contra he
  have hd := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n,h⟩ := exists_nat_gt (f 1 / |f t - t * f 1|)
  rw [div_lt_iff₀ hd,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul] at h
  let m : ℕ := ⌊(n:ℝ) * t⌋₊
  have hl : (m:ℝ) ≤ n*t := Nat.floor_le (by positivity)
  have hu : (n:ℝ)*t ≤ ((m+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have h1 := hb _ one_pos
  have hl' := hm (show 0 < 1 + (m:ℝ)*1 by positivity)
    (show 1 + (m:ℝ)*1 ≤ 1 + (n:ℝ)*t by simpa)
  have hu' := hm (show 0 < 1 + (n:ℝ)*t by positivity)
    (show 1 + (n:ℝ)*t ≤ 1 + ((m+1:ℕ):ℝ)*1 by simpa only [mul_one,add_le_add_iff_left])
  rw [hn _ one_pos,hn _ ht] at hl'
  rw [hn _ ht,hn _ one_pos,Nat.cast_succ] at hu'
  have lo := mul_le_mul_of_nonneg_right hl h1
  have up := mul_le_mul_of_nonneg_right hu h1
  rw [Nat.cast_succ] at up
  exact h.not_ge (abs_le.mpr ⟨by linarith only [hl',up],by linarith only [hu',lo]⟩)

structure Clock (q : ℝ → ℝ) : Prop where
  mul : ∀ s t, 0 < s → 0 < t → q (s+t) = q s * q t
  range : ∀ t, 0 < t → q t ∈ Icc (0:ℝ) 1

namespace Clock
variable {q : ℝ → ℝ} (h : Clock q)
include h

lemma nat_power (ht : 0 < t) (n : ℕ) : q ((n+1 : ℝ) * t) = q t ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,h.mul _ _ (by positivity) ht,ih,pow_succ _ (n+1)]

lemma positive (hs : 0 < s) (hp : 0 < q s) (ht : 0 < t) : 0 < q t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t / s)
  have he : 0 < ((n:ℝ)+1)*s - t :=
    sub_pos.mpr ((div_lt_iff₀ hs).mp (hn.trans (lt_add_one _)))
  have hx := h.mul t _ ht he
  rw [add_sub_cancel,h.nat_power hs] at hx
  by_contra! hz
  rw [hz.antisymm (h.range t ht).1,zero_mul] at hx
  exact (pow_pos hp _).ne hx.symm

lemma exponential (hp : 0 < q 1) (ht : 0 < t) :
    q t = Real.exp (-(t * -Real.log (q 1))) := by
  have hn := fun u (hu : 0 < u) => h.positive one_pos hp hu
  have he : -Real.log (q t) = t * -Real.log (q 1) := by
    refine additive_linear (f:=fun x => -Real.log (q x)) (fun u hu => neg_nonneg.mpr
      (Real.log_nonpos (h.range u hu).1 (h.range u hu).2)) ?_ ht
    intro s r hs hr
    rw [h.mul s r hs hr,Real.log_mul (hn s hs).ne' (hn r hr).ne',neg_add]
  rw [← he,neg_neg,Real.exp_log (hn t ht)]

end Clock
end ScalarStep
end ChargeLimit.Heat
