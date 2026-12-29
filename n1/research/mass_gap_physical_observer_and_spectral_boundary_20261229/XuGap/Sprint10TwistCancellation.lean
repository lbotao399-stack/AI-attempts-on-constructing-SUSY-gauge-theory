import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Signed response of a smooth periodic trace. No positivity of the summands
is needed. An approximate period incurs an explicit endpoint discrepancy.
-/

namespace XuGap.Sprint10
open Set

theorem centered_slope (f g h : ℝ → ℝ) (P M x : ℝ) (hP : 0 < P)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (h y) y)
    (hm : ∀ y, |h y| ≤ M) :
    |g x| ≤ |f (x - P / 2 + P) - f (x - P / 2)| / P + P / 2 * M := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g
    (show x - P / 2 < x - P / 2 + P by linarith) hc.continuousOn (fun y _ => hf y)
  rw [add_sub_cancel_left] at he
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := h) (fun y _ => (hg y).hasDerivWithinAt)
    (fun y _ => (Real.norm_eq_abs _).trans_le (hm y)) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ z) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hd
  have hdist : |x - z| ≤ P / 2 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hm0 := (abs_nonneg _).trans (hm x)
  calc
    |g x| ≤ |g z| + |g x - g z| := by
      simpa using abs_add_le (g z) (g x - g z)
    _ ≤ |g z| + M * (P / 2) :=
      add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hdist hm0))
    _ = _ := by rw [he, abs_div, abs_of_pos hP, mul_comm M]

theorem periodic_next (f g : ℝ → ℝ) (P : ℝ) (hp : Function.Periodic f P)
    (hd : ∀ y, HasDerivAt f (g y) y) : Function.Periodic g P := by
  intro x
  have he : (fun y => f (y + P)) = f := funext hp
  have ht := HasDerivAt.comp_add_const x P (hd (x + P))
  rw [he] at ht
  exact ht.unique (hd x)

/-- The first derivative loses one factor P/2 per additional derivative.
Only the zeroth order observable must be periodic. -/
theorem twist_cancellation (k : ℕ) (F : ℕ → ℝ → ℝ) (P M : ℝ) (hP : 0 < P)
    (hp : Function.Periodic (F 0) P)
    (hd : ∀ j ≤ k, ∀ y, HasDerivAt (F j) (F (j + 1) y) y)
    (hm : ∀ y, |F (k + 1) y| ≤ M) (x : ℝ) :
    |F 1 x| ≤ (P / 2) ^ k * M := by
  induction k generalizing F x with
  | zero => simpa using hm x
  | succ k ih =>
    have hg : ∀ y, |F 2 y| ≤ (P / 2) ^ k * M := fun y =>
      ih (fun j => F (j + 1)) (periodic_next _ _ _ hp (hd 0 (Nat.zero_le _)))
        (fun j hj => hd (j + 1) (Nat.succ_le_succ hj)) hm y
    have h := centered_slope (F 0) (F 1) (F 2) P _ x hP (hd 0 (Nat.zero_le _))
      (hd 1 (Nat.succ_le_succ (Nat.zero_le _))) hg
    rw [hp (x - P / 2), sub_self, abs_zero, zero_div, zero_add, ← mul_assoc,
      ← pow_succ'] at h
    exact h

end XuGap.Sprint10
#print axioms XuGap.Sprint10.centered_slope
#print axioms XuGap.Sprint10.periodic_next
#print axioms XuGap.Sprint10.twist_cancellation
