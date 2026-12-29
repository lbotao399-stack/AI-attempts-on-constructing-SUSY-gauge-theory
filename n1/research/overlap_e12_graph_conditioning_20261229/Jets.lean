import FourierPrice

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


variable {ι A : Type*} [NormedCommRing A]

/-- A recursive bound on ordered jets. Include the value at every order.
    No commutation of the invariant directions is imposed. -/
def holds (D : ι → A →+ A) (x : A) (B : ℝ) : ℕ → Prop
  | 0 => ‖x‖ ≤ B
  | n + 1 => ‖x‖ ≤ B ∧ ∀ i, holds D (D i x) B n

variable {D : ι → A →+ A} {a b : ℝ} {x y : A} {n : ℕ}

theorem level_zero (h : holds D x a n) : ‖x‖ ≤ a := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem increase (h : holds D x a n) (hab : a ≤ b) : holds D x b n := by
  induction n generalizing x with
  | zero => exact (level_zero h).trans hab
  | succ n ih => exact ⟨h.1.trans hab, fun i => ih (h.2 i)⟩

theorem restrict (h : holds D x a (n+1)) : holds D x a n := by
  induction n generalizing x with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

theorem jet_add (hx : holds D x a n) (hy : holds D y b n) :
    holds D (x+y) (a+b) n := by
  induction n generalizing x y with
  | zero => exact (norm_add_le _ _).trans (add_le_add (level_zero hx) (level_zero hy))
  | succ n ih =>
    refine ⟨(norm_add_le _ _).trans (add_le_add hx.1 hy.1), fun i => ?_⟩
    rw [map_add]
    exact ih (hx.2 i) (hy.2 i)

theorem jet_neg (hx : holds D x a n) : holds D (-x) a n := by
  induction n generalizing x with
  | zero => simpa [holds] using level_zero hx
  | succ n ih =>
    refine ⟨by rw [norm_neg]; exact hx.1, fun i => ?_⟩
    rw [map_neg]
    exact ih (hx.2 i)

theorem jet_product (mul : ∀ i z w, D i (z*w) = (D i z)*w + z*(D i w))
    (hx : holds D x a n) (hy : holds D y b n) :
    holds D (x*y) (2^n*a*b) n := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero, one_mul, holds]
    exact (norm_mul_le _ _).trans (mul_le_mul (level_zero hx) (level_zero hy)
      (norm_nonneg _) ((norm_nonneg _).trans (level_zero hx)))
  | succ n ih =>
    have hl := level_zero (ih (restrict hx) (restrict hy))
    have hp := (norm_nonneg _).trans hl
    rw [show (2:ℝ)^(n+1)*a*b = 2^n*a*b+2^n*a*b by ring]
    refine ⟨hl.trans (le_add_of_nonneg_right hp), fun i => ?_⟩
    rw [mul]
    exact jet_add (ih (hx.2 i) (restrict hy)) (ih (restrict hx) (hy.2 i))

theorem inverse_rule (mul : ∀ i z w, D i (z*w) = (D i z)*w + z*(D i w))
    (hone : ∀ i, D i 1 = 0) (he : x*y = 1) (i : ι) :
    D i y = -(y*(D i x)*y) := by
  have h : (D i x)*y + x*(D i y) = 0 := by rw [← mul, he, hone]
  have ht : y*((D i x)*y + x*(D i y)) = 0 := by rw [h, mul_zero]
  apply eq_neg_of_add_eq_zero_left
  calc
    D i y + y*(D i x)*y = (x*y)*(D i y) + y*(D i x)*y := by rw [he, one_mul]
    _ = y*((D i x)*y + x*(D i y)) := by ring
    _ = 0 := ht

def invPrice : ℕ → ℝ
  | 0 => 2
  | n + 1 => max 2 (2^n*(2^n * invPrice n * 1)*invPrice n)

/-- Certify all fixed inverse derivative orders from a zeroth-order bound. -/
theorem inverse_jet (mul : ∀ i z w, D i (z*w) = (D i z)*w + z*(D i w))
    (hone : ∀ i, D i 1 = 0) (he : x*y = 1)
    (hy : ‖y‖ ≤ 2) (hx : ∀ i, holds D (D i x) 1 n) :
    holds D y (invPrice (n+1)) (n+1) := by
  have h : holds D y (invPrice n) n := by
    induction n with
    | zero => exact hy
    | succ n ih =>
      have h' := ih (fun i => restrict (hx i))
      refine ⟨hy.trans (le_max_left _ _), fun i => ?_⟩
      rw [inverse_rule mul hone he]
      exact increase (jet_neg (jet_product mul
        (jet_product mul h' (restrict (hx i))) h')) (le_max_right _ _)
  refine ⟨hy.trans (le_max_left _ _), fun i => ?_⟩
  rw [inverse_rule mul hone he]
  exact increase (jet_neg (jet_product mul (jet_product mul h (hx i)) h))
    (le_max_right _ _)

theorem inverse_difference (mul : ∀ i z w, D i (z*w) = (D i z)*w + z*(D i w))
    (he : x*y = 1) (hy : holds D y a n) (hz : holds D (1-x) b n) :
    holds D (y-1) (2^n*a*b) n := by
  rw [show y-1 = y*(1-x) by rw [mul_sub, mul_one, mul_comm y x, he]]
  exact jet_product mul hy hz

#print axioms Overlap.GraphCondition.holds
#print axioms Overlap.GraphCondition.level_zero
#print axioms Overlap.GraphCondition.increase
#print axioms Overlap.GraphCondition.restrict
#print axioms Overlap.GraphCondition.jet_add
#print axioms Overlap.GraphCondition.jet_neg
#print axioms Overlap.GraphCondition.jet_product
#print axioms Overlap.GraphCondition.inverse_rule
#print axioms Overlap.GraphCondition.invPrice
#print axioms Overlap.GraphCondition.inverse_jet
#print axioms Overlap.GraphCondition.inverse_difference

end Overlap.GraphCondition
