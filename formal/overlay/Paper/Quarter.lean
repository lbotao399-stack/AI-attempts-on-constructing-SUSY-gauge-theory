import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-! # Stability of the real one-step recurrence

The array estimate runs from fine to coarse. The coupling is fixed
at the coarse end. Weight the coupling differences first, then sum
in the other direction to recover the full contraction factor. -/

namespace Paper
open Finset
noncomputable section

/-- After weighting the coupling differences by four per step,
their sum is at most half the initial discrepancy of the arrays. -/
theorem quarter_sum {k : ℕ} (W f : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (zero : W 0 = 0) (p : ∀ i, 0 ≤ W i) (q : ∀ i, 0 ≤ f i)
    (price : ∑ i ∈ range k, f i ≤ 1/4)
    (step : ∀ i < k, W (i+1) ≤ W i/4 + f i * (a + ∑ j ∈ range k, W (j+1))) :
    (∑ i ∈ range k, W (i+1)) ≤ a/2 ∧ ∀ i ≤ k, W i ≤ 3*a/8 := by
  let S := ∑ j ∈ range k, W (j+1)
  have b : 0 ≤ S := sum_nonneg fun j _ => p _
  have e : ∑ j ∈ range k, W j ≤ S := by
    have h := (sum_range_succ W k).symm.trans (sum_range_succ' W k)
    rw [zero,add_zero] at h
    exact (le_add_of_nonneg_right (p k)).trans_eq h
  have h := sum_le_sum (s:=range k) fun i u => step i (mem_range.mp u)
  rw [sum_add_distrib,← sum_div,← sum_mul] at h
  have d := mul_le_mul_of_nonneg_right price (add_nonneg ha b)
  have t : S ≤ a/2 := by
    change S ≤ _ + _ * (a+S) at h
    linarith only [h,e,d]
  have u (i) (hi : i ≤ k) : W i ≤ (∑ j ∈ range i, f j)*(a+S) := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      rw [sum_range_succ,add_mul]
      exact (step i hi).trans (add_le_add_left
        ((show W i / 4 ≤ W i by linarith only [p i]).trans (ih (by omega))) _)
  refine ⟨t,fun i hi => (u i hi).trans ?_⟩
  have g := (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono hi)
    (fun j _ _ => q j)).trans price
  exact (mul_le_mul_of_nonneg_right g (add_nonneg ha b)).trans (by linarith only [t])

/-- Two trajectories share the prescribed coupling at level zero.
A i t means that the arrays at level i are within t in their own units.
The second inequality in step runs in the opposite direction to the first.
No complex continuation is required for this comparison. -/
theorem quarter_decay {k : ℕ} (A : ℕ → ℝ → Prop) (b f : ℕ → ℝ)
    (mono : ∀ i, ∀ {s t}, s ≤ t → A i s → A i t)
    (zero : b 0 = 0) (p : ∀ i, 0 ≤ b i) (q : ∀ i, 0 ≤ f i)
    (price : ∑ i ∈ range k, f i ≤ 1/4)
    (step : ∀ i < k, ∀ t, 0 ≤ t → A (i+1) t →
      A i ((t+b (i+1))/4) ∧ b (i+1) ≤ b i + f i*(t+b (i+1)))
    {a : ℝ} (ha : 0 ≤ a) (top : A k a) :
    (∑ i ∈ range k, 4^(k-(i+1)) * b (i+1)) ≤ a/2 ∧
      ∀ i ≤ k, A i ((3*a/2)/4^(k-i)) ∧ b i ≤ (3*a/8)/4^(k-i) := by
  let F := fun i => (4:ℝ)^(k-i)
  let W := fun i => F i*b i
  let S := fun i => ∑ j ∈ range i, W (j+1)
  let T := fun i => a + S k - S i
  have g (i) : 0 < F i := pow_pos (by norm_num) _
  have h (i) : 0 ≤ W i := mul_nonneg (g i).le (p i)
  have l (i) (u : i ≤ k) : 0 ≤ T i := sub_nonneg.mpr
    ((sum_le_sum_of_subset_of_nonneg (f:=fun j => W (j+1)) (range_mono u)
      (fun j _ _ => h _)).trans (le_add_of_nonneg_left ha))
  have fd (i) (u : i < k) : F i = F (i+1)*4 := by
    unfold F
    rw [show k-i = k-(i+1)+1 by omega,pow_succ]
  have td (i) : T (i+1)/F (i+1) + b (i+1) = T i/F (i+1) := by
    rw [eq_div_iff (g _).ne',add_mul,div_mul_cancel₀ _ (g _).ne']
    unfold T S
    rw [sum_range_succ]
    unfold W
    ring
  have a' (i) (u : i ≤ k) : A i (T i/F i) := by
    induction u using Nat.decreasingInduction with
    | self => simpa [T,F] using top
    | of_succ i hi ih =>
      have w := (step i hi _ (div_nonneg (l _ hi) (g _).le) ih).1
      rw [td,div_div,← fd i hi] at w
      exact w
  have z (i) (u : i < k) : W (i+1) ≤ W i/4 + f i*(a+S k) := by
    have v := (step i u _ (div_nonneg (l _ u) (g _).le) (a' _ u)).2
    rw [td] at v
    have t := mul_le_mul_of_nonneg_left v (g (i+1)).le
    rw [mul_add,mul_left_comm _ (f i),mul_div_cancel₀ _ (g _).ne'] at t
    have r : F (i+1)*b i = W i/4 := by unfold W; rw [fd i u]; ring
    rw [r] at t
    have d : 0 ≤ S i := sum_nonneg fun j _ => h _
    exact t.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ d) (q i)) _)
  obtain ⟨w,v⟩ := quarter_sum W f ha (by simp [W,zero]) h q price z
  refine ⟨w,fun i hi => ⟨mono i (div_le_div_of_nonneg_right ?_ (g i).le) (a' i hi),?_⟩⟩
  · have d : 0 ≤ S i := sum_nonneg fun j _ => h _
    change S k ≤ a/2 at w
    unfold T
    linarith only [w,d]
  · rw [le_div_iff₀ (g i),mul_comm]
    exact v i hi

/-- Convert the increment estimate into a forward estimate for the
absolute coupling discrepancy, using the increasing strip radii. -/
theorem quarter_comparison {k : ℕ} (A : ℕ → ℝ → Prop) (d r f : ℕ → ℝ)
    (mono : ∀ i, ∀ {s t}, s ≤ t → A i s → A i t)
    (p : ∀ i, 0 < r i) (m : Monotone r) (q : ∀ i, 0 ≤ f i)
    (price : ∑ i ∈ range k, f i ≤ 1/4)
    (step : ∀ i < k, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → A (i+1) a → |d (i+1)| ≤ r (i+1)*b →
      A i ((a+b)/4) ∧ |d (i+1)-d i| ≤ f i * r (i+1) * (a+b))
    (zero : d 0 = 0) {a : ℝ} (ha : 0 ≤ a) (top : A k a) :
    (∑ i ∈ range k, 4^(k-(i+1)) * (|d (i+1)|/r (i+1))) ≤ a/2 ∧
      ∀ i ≤ k, A i ((3*a/2)/4^(k-i)) ∧ |d i| ≤ r i*((3*a/8)/4^(k-i)) := by
  let b := fun i => |d i|/r i
  have u (i) : 0 ≤ b i := div_nonneg (abs_nonneg _) (p i).le
  have g (i) : r i * b i = |d i| := mul_div_cancel₀ _ (p i).ne'
  have h (i) (hi : i < k) (t : ℝ) (ht : 0 ≤ t) (e : A (i+1) t) :
      A i ((t+b (i+1))/4) ∧ b (i+1) ≤ b i + f i * (t+b (i+1)) := by
    obtain ⟨w,v⟩ := step i hi t _ ht (u _) e (g _).symm.le
    refine ⟨w, (mul_le_mul_iff_right₀ (p (i+1))).mp ?_⟩
    rw [g,mul_add,← mul_assoc,mul_comm (r (i+1)) (f i)]
    have t' := mul_le_mul_of_nonneg_right (m (Nat.le_succ i)) (u i)
    rw [g] at t'
    linarith only [t',v,abs_sub_abs_le_abs_sub (d (i+1)) (d i)]
  obtain ⟨t,v⟩ := quarter_decay A b f mono (by simp [b,zero]) u q price h ha top
  refine ⟨t,fun i hi => ⟨(v i hi).1,?_⟩⟩
  rw [← g i]
  exact mul_le_mul_of_nonneg_left (v i hi).2 (p i).le

end
end Paper
