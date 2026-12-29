import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Absolute errors with unsuppressed relevant transport. Depth m starts at
level s and includes the bare endpoint s+m. All bounds are for positive
majorants. No lower estimate for a signed physical error is inferred.
-/

namespace XuGap.Sprint18

open Finset Real

noncomputable section

variable (B f : ℕ → ℝ)

def cost (s : ℕ) : ℕ → ℝ
  | 0 => f s
  | m + 1 => f s + B s * cost (s+1) m

theorem cost_sum (s m : ℕ) :
    cost B f s m = ∑ j ∈ range (m+1), (∏ i ∈ range j, B (s+i)) * f (s+j) := by
  induction m generalizing s with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost, sum_range_succ', ih, mul_sum, add_comm]
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [prod_range_succ']
      have sh : (fun i => B (s + (i + 1))) = (fun i => B (s+1+i)) := by
        funext i
        rw [show s+(i+1) = s+1+i by omega]
      rw [sh, Nat.add_zero, show s+(j+1) = s+1+j by omega]
      rw [← mul_assoc, mul_comm (B s)]
      rfl
    · simp

/-- Unroll any true downward recurrence. f at the upper endpoint must
also bound the original bare error. -/
theorem recurrence (hB : ∀ i, 0 ≤ B i) (e : ℕ → ℝ) (s m : ℕ)
    (ht : e (s+m) ≤ f (s+m))
    (h : ∀ i, s ≤ i → i < s+m → e i ≤ f i + B i * e (i+1)) :
    e s ≤ cost B f s m := by
  induction m generalizing s with
  | zero => simpa [cost] using ht
  | succ m ih =>
    rw [cost]
    apply (h s le_rfl (by omega)).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (hB s)
    apply ih
    · rwa [show s+1+m = s+(m+1) by omega]
    · exact fun i hi hj => h i (by omega) (by omega)

/-- Exact pointwise threshold at all starting ages and all horizons.
The least admissible reserve is the supremum of the finite costs. -/
theorem budget_iff (hB : ∀ i, 0 ≤ B i) (hf : ∀ i, 0 ≤ f i) (R : ℕ → ℝ) :
    (∀ s m, cost B f s m ≤ R s) ↔
      ∃ W : ℕ → ℝ, (∀ s, 0 ≤ W s) ∧ (∀ s, W s ≤ R s) ∧
        ∀ s, f s + B s * W (s+1) ≤ W s := by
  constructor
  · intro h
    let W := fun s => sSup (Set.range (cost B f s))
    have hb (s : ℕ) : BddAbove (Set.range (cost B f s)) :=
      ⟨R s, by rintro _ ⟨m, rfl⟩; exact h s m⟩
    have hw (s m : ℕ) : cost B f s m ≤ W s :=
      le_csSup (hb s) (Set.mem_range_self m)
    have h0 (s : ℕ) : f s ≤ W s := hw s 0
    refine ⟨W, fun s => (hf s).trans (h0 s), ?_, ?_⟩
    · exact fun s => csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨m, rfl⟩
        exact h s m)
    · intro s
      rcases (hB s).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, add_zero]
        exact h0 s
      rw [add_comm, ← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ hp]
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨m, rfl⟩
      rw [le_div_iff₀ hp, mul_comm, le_sub_iff_add_le, add_comm]
      exact hw s (m+1)
  · rintro ⟨W, h0, hw, h⟩ s m
    apply le_trans _ (hw s)
    induction m generalizing s with
    | zero => exact (le_add_of_nonneg_right (mul_nonneg (hB s) (h0 (s+1)))).trans (h s)
    | succ m ih =>
      rw [cost]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (s+1)) (hB s))).trans (h s)

/-- Half of the local scale can be reserved for all later levels together. -/
theorem half_reserve (hB : ∀ i, 0 ≤ B i) (W : ℕ → ℝ) (Wpos : ∀ i, 0 ≤ W i)
    (hf : ∀ i, f i ≤ W i) (hs : ∀ i, B i * W (i+1) ≤ W i / 2) (s m : ℕ) :
    cost B f s m ≤ 2 * W s := by
  induction m generalizing s with
  | zero =>
    have hw := Wpos s
    rw [cost]
    linarith [hf s]
  | succ m ih =>
    rw [cost]
    linarith [hf s, hs s, mul_le_mul_of_nonneg_left (ih (s+1)) (hB s)]

/-- A single-step test for the original Pair units t = c T.
The ratio need only be 3/2, even in the smallest odd scale case. -/
theorem exp_step {t u b : ℝ} (ht : 8 ≤ t) (hu : 3*t ≤ 2*u)
    (hb : b ≤ exp (t/8)) : b * exp (-u) ≤ exp (-t) / 2 := by
  calc
    _ ≤ exp (t/8) * exp (-u) := mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ ≤ exp (-t) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
      apply (mul_le_mul_of_nonneg_left h2 (mul_pos (exp_pos _) (exp_pos _)).le).trans
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith

/-- Local defects need no winding label. The size in the true units is
what matters. B also transports the smaller incoming P differences. -/
theorem exp_cost (t : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (ht : ∀ i, 8 ≤ t i)
    (hu : ∀ i, 3 * t i ≤ 2 * t (i+1)) (hb : ∀ i, B i ≤ exp (t i / 8))
    (hf : ∀ i, f i ≤ exp (-t i)) (s m : ℕ) :
    cost B f s m ≤ 2 * exp (-t s) := by
  exact half_reserve B f hB (fun i => exp (-t i)) (fun i => (exp_pos _).le)
    hf (fun i => exp_step (ht i) (hu i) (hb i)) s m

/-- Include the polynomial at the birth level as in Pair (5).
Take t to be half of the available initial exponential rate times T. -/
theorem inclusive_birth (t : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (ht : ∀ i, 8 ≤ t i)
    (hu : ∀ i, 3 * t i ≤ 2 * t (i+1)) (hb : ∀ i, B i ≤ exp (t i / 8))
    (s m : ℕ) :
    (∑ j ∈ range (m+1), (∏ i ∈ range (j+1), B (s+i)) * exp (-2 * t (s+j))) ≤
      2 * exp (-t s) := by
  let g := fun i => B i * exp (-2*t i)
  have hg (i) : g i ≤ exp (-t i) := by
    apply (mul_le_mul_of_nonneg_right (hb i) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith [ht i]
  have h := exp_cost B g t hB ht hu hb hg s m
  rw [cost_sum] at h
  apply le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  rw [prod_range_succ, mul_assoc]

/-- Charge each emitted scalar once. V is the actual number of roots,
for instance n^4 L^(4s). No propagation of an already extracted scalar. -/
theorem scalar_volume (t V : ℕ → ℝ) (ht : ∀ i, 8 ≤ t i)
    (hu : ∀ i, 3*t i ≤ 2*t (i+1)) (hv : ∀ i, 0 ≤ V i)
    (hr : ∀ i, V (i+1) ≤ V i * exp (t i/8))
    (hf : ∀ i, f i ≤ 2 * exp (-t i)) (s m : ℕ) :
    (∑ j ∈ range (m+1), V (s+j) * f (s+j)) ≤ 4 * V s * exp (-t s) := by
  let W := fun i => 2 * V i * exp (-t i)
  have hn (i) : 0 ≤ W i := mul_nonneg (mul_nonneg (by norm_num) (hv i)) (exp_pos _).le
  have hg (i) : V i * f i ≤ W i := by
    apply (mul_le_mul_of_nonneg_left (hf i) (hv i)).trans
    exact le_of_eq (by unfold W; ring1)
  have hs (i) : 1 * W (i+1) ≤ W i / 2 := by
    rw [one_mul]
    unfold W
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr i) (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le).trans
    have h := exp_step (ht i) (hu i) (le_refl (exp (t i / 8)))
    linarith [mul_le_mul_of_nonneg_left h (hv i)]
  have hh := half_reserve (fun _ => 1) (fun i => V i * f i) (fun _ => zero_le_one)
    W hn hg hs s m
  rw [cost_sum] at hh
  simp only [prod_const_one, one_mul] at hh
  apply hh.trans
  exact le_of_eq (by unfold W; ring1)

/-- A nonnegative leakage that is just inverse to the amplification
accumulates linearly. This is a counterexample in the majorant recurrence. -/
theorem critical_leak (a : ℝ) (s m : ℕ) :
    cost (fun _ => exp a) (fun i => exp (-(i:ℝ)*a)) s m =
      ((m:ℝ) + 1) * exp (-(s:ℝ)*a) := by
  induction m generalizing s with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost, ih, ← mul_assoc, mul_comm (exp a), mul_assoc, ← exp_add]
    push_cast
    rw [show a + -((s:ℝ)+1)*a = -(s:ℝ)*a by ring1]
    ring1

/-- With a positive constant logarithmic amplification a, even the last
summand is large whenever the suppression exponent is below j*a.
This statement only concerns the propagated absolute envelope. -/
theorem final_term (a : ℝ) (p : ℕ → ℝ) (m : ℕ) :
    (m:ℝ) * a - p m + 1 ≤ cost (fun _ => exp a) (fun i => exp (-p i)) 0 m := by
  rw [cost_sum, sum_range_succ]
  have h : 0 ≤ ∑ j ∈ range m, (∏ _i ∈ range j, exp a) * exp (-p (0+j)) :=
    sum_nonneg (fun _ _ => mul_nonneg (prod_nonneg (fun _ _ => (exp_pos _).le)) (exp_pos _).le)
  apply le_trans _ (le_add_of_nonneg_left h)
  rw [prod_const, card_range, Nat.zero_add, ← Real.exp_nat_mul, ← exp_add, ← sub_eq_add_neg]
  exact Real.add_one_le_exp _

end
end XuGap.Sprint18

#print axioms XuGap.Sprint18.cost_sum
#print axioms XuGap.Sprint18.recurrence
#print axioms XuGap.Sprint18.budget_iff
#print axioms XuGap.Sprint18.half_reserve
#print axioms XuGap.Sprint18.exp_step
#print axioms XuGap.Sprint18.exp_cost
#print axioms XuGap.Sprint18.inclusive_birth
#print axioms XuGap.Sprint18.scalar_volume
#print axioms XuGap.Sprint18.critical_leak
#print axioms XuGap.Sprint18.final_term
