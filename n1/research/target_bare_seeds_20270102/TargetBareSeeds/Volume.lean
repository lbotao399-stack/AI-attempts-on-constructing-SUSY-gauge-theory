import TargetBareSeeds.Budget

/-! The exponential volume factor can be taken outside the entire sum. Absolute values of the original local constant suffice even if its sign was not supplied. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
variable {V W A B : Type}
theorem share_abs (j : ℕ) (C : ℝ) (w : Word V) :
    |share C j w| = share |C| j w := by
  induction w with
  | nil => exact abs_one
  | cons e w ih =>
    rw [share_cons,share_cons,abs_mul,abs_mul,ih,abs_of_nonneg (price_pos _ _)]

theorem share_mono {C T : ℝ} (c : 0 ≤ C) (h : C ≤ T) (j : ℕ) (w : Word V) :
    share C j w ≤ share T j w := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    rw [share_cons,share_cons]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h (price_pos _ _)) ih
      (share_pos c _ _) (mul_nonneg (c.trans h) (price_pos _ _))

theorem sum_budget (l : List A) (z : ℝ) (f : A → ℂ) (b : A → ℝ)
    (h : ∀ a ∈ l, ‖f a‖ ≤ z * b a) : ‖(l.map f).sum‖ ≤ z * (l.map b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h _ List.mem_cons_self)
      (ih (fun e he => h _ (List.mem_cons_of_mem _ he))))

theorem total (S : W → List (Term V)) (A : Finset W) (j K : ℕ)
    (C d ε : ℝ) (he : 0 < ε) (w : Word W) (ha : ∀ e ∈ w, e.1 ∈ A)
    (T : Word V → ℂ)
    (h : ∀ u ∈ liftWord S w,
      ‖T u‖ ≤ Real.exp (C * d^4) * share (C / ε^K) j u) :
    ‖((liftWord S w).map T).sum‖ ≤ Real.exp (C * d^4) *
      share (copies S A * |C| / ε^K) (j + depth S A) w := by
  have h₀ : ∀ u ∈ liftWord S w, ‖T u‖ ≤ Real.exp (C * d^4) * share (|C| / ε^K) j u := by
    intro u hu
    refine (h u hu).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    simpa only [share_abs,abs_div,abs_of_pos (pow_pos he K)] using
      le_abs_self (share (C / ε^K) j u)
  rw [mul_div_assoc]
  exact (sum_budget _ _ _ _ h₀).trans
    (mul_le_mul_of_nonneg_left (share_order S A (by positivity) j w ha) (Real.exp_pos _).le)

theorem enlarge_C (S : W → List (Term V)) (A : Finset W) (j K : ℕ)
    (C d ε : ℝ) (he : 0 < ε) (w : Word W) :
    Real.exp (C * d^4) * share (copies S A * |C| / ε^K) j w ≤
      Real.exp ((max (copies S A : ℝ) 1) * |C| * d^4) *
        share ((max (copies S A : ℝ) 1) * |C| / ε^K) j w := by
  have h : C ≤ (max (copies S A : ℝ) 1) * |C| :=
    (le_abs_self C).trans (le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _))
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))) ?_
    (share_pos (by positivity) _ _) (Real.exp_pos _).le
  exact share_mono (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) (by positivity)) _ _

end
end TargetBareSeeds

#print axioms TargetBareSeeds.share_abs
#print axioms TargetBareSeeds.share_mono
#print axioms TargetBareSeeds.sum_budget
#print axioms TargetBareSeeds.total
#print axioms TargetBareSeeds.enlarge_C
