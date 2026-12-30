import XuGap.Sprint103Collision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Two passes at fixed label weights. The squared linear envelope x
is propagated separately from the column, which need not be invertible
on the full array space. The extraction multiplier is paid just once. -/
noncomputable section
namespace XuGap.Sprint170
open XuGap.Sprint103

def rate (L : ℝ) := 17 / 9 / L

def pairPrice (P D b : ℝ) := (b * (17 / 9) * (1 + D * (12 / 5)) * 2 + 1) * P

/-- The same Costs fields as in Sprint103, measured again in degrees one
and two only. W now counts just the quadratic scalar. The quantity a is
the full backward multiplier, including all child roots. -/
structure PairPass (c : Costs) (x : ℕ → ℝ) (N : ℕ) (L j P D a b : ℝ) : Prop where
  large : 2 < L
  P0 : 0 ≤ P
  D0 : 0 ≤ D
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  contract : a * rate L ≤ 1 / 2
  pos : ∀ s ≤ N, 0 ≤ c.Q s ∧ 0 ≤ c.Z s
  start : x 0 ≤ j^2
  advance : ∀ s < N, x (s+1) ≤ (16 / 9 / L) * x s
  linear : ∀ s ≤ N, c.J s ^ 2 ≤ x s
  loss : ∀ s < N, 0 ≤ c.p s ∧ c.p s * (16 / 17)^s ≤ P
  fine : c.Q N + c.Z N = 0
  down : ∀ s < N, c.Q s + c.Z s ≤ a * c.Q (s+1) + c.p s * c.J (s+1)^2
  coarse : c.V 0 = 0
  up : ∀ s < N, c.V (s+1) ≤ (4 / 3 / L) * (c.V s + c.Z s)
  full : ∀ s ≤ N, c.H s ≤ c.Q s + D * c.V s
  extract : ∀ s < N, c.W s ≤ b * L * c.H (s+1) + c.p s * c.J (s+1)^2

variable {c : Costs} {x : ℕ → ℝ} {N : ℕ} {L j P D a b : ℝ}
  (h : PairPass c x N L j P D a b)
include h

theorem PairPass.birth {s : ℕ} (hs : s < N) :
    c.p s * c.J (s+1)^2 ≤ P * j^2 * rate L ^ s := by
  have hl : 0 < L := by linarith only [h.large]
  have hr : 0 < rate L := by unfold rate; positivity
  have ht : 16 / 9 / L ≤ 1 := (div_le_iff₀ hl).2 (by linarith only [h.large])
  have hx : ∀ i ≤ N, x i ≤ j^2 * (16 / 9 / L)^i := by
    intro i hi
    induction i with
    | zero => simpa using h.start
    | succ i ih =>
      exact (h.advance i hi).trans ((mul_le_mul_of_nonneg_left
        (ih (Nat.le_of_succ_le hi)) (by positivity)).trans_eq (by ring))
  have step := (h.linear (s+1) hs).trans (hx _ hs)
  rw [pow_succ (16 / 9 / L) s, ← mul_assoc (j^2)] at step
  have red := step.trans (mul_le_of_le_one_right (by positivity) ht)
  have hp := h.loss s hs
  calc
    _ ≤ c.p s * (j^2 * (16 / 9 / L)^s) := mul_le_mul_of_nonneg_left red hp.1
    _ = c.p s * (16 / 17)^s * j^2 * rate L^s := by
      rw [show (16 / 9 / L) = 16 / 17 * rate L by unfold rate; ring, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp.2
      (sq_nonneg j)) (pow_nonneg hr.le _)

theorem PairPass.descend {s : ℕ} (hs : s ≤ N) :
    c.Q s + c.Z s ≤ 2 * P * j^2 * rate L ^ s := by
  have hl : 0 < L := by linarith only [h.large]
  have hr : 0 < rate L := by unfold rate; positivity
  have hp := h.P0
  induction hs using Nat.decreasingInduction with
  | self => rw [h.fine]; positivity
  | of_succ s hs ih =>
    have hq := (le_add_of_nonneg_right (h.pos _ hs).2).trans ih
    refine (h.down s hs).trans ((add_le_add (mul_le_mul_of_nonneg_left hq h.a0)
      (h.birth hs)).trans ?_)
    rw [pow_succ (rate L) s]
    have hc := mul_le_mul_of_nonneg_right h.contract
      (show 0 ≤ 2 * P * j^2 * rate L ^ s by positivity)
    linarith only [hc]

theorem PairPass.ascend {s : ℕ} (hs : s ≤ N) :
    c.V s ≤ 12 / 5 * (2 * P * j^2) * rate L ^ s := by
  have hl : 0 < L := by linarith only [h.large]
  have hp := h.P0
  induction s with
  | zero => rw [h.coarse, pow_zero]; positivity
  | succ s ih =>
    have hi := Nat.le_of_succ_le hs
    have hz := (le_add_of_nonneg_left (h.pos _ hi).1).trans (h.descend hi)
    refine (h.up s hs).trans ((mul_le_mul_of_nonneg_left (add_le_add (ih hi) hz)
      (by positivity)).trans_eq ?_)
    rw [pow_succ (rate L) s]
    unfold rate
    ring

theorem PairPass.scalar {s : ℕ} (hs : s < N) :
    c.W s ≤ pairPrice P D b * j^2 * rate L ^ s := by
  have hl : 0 < L := by linarith only [h.large]
  have hb := h.b0
  have hq := (le_add_of_nonneg_right (h.pos _ hs).2).trans (h.descend hs)
  have hh := (h.full _ hs).trans (add_le_add hq
    (mul_le_mul_of_nonneg_left (h.ascend hs) h.D0))
  refine (h.extract s hs).trans ((add_le_add (mul_le_mul_of_nonneg_left hh
    (by positivity)) (h.birth hs)).trans_eq ?_)
  rw [pow_succ (rate L) s]
  have he : L * rate L = 17 / 9 := by unfold rate; field_simp; ring
  unfold pairPrice
  linear_combination (b * (1 + D * (12 / 5)) * 2 * P * j^2 * rate L ^ s) * he

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.PairPass.birth
#print axioms XuGap.Sprint170.PairPass.descend
#print axioms XuGap.Sprint170.PairPass.ascend
#print axioms XuGap.Sprint170.PairPass.scalar
