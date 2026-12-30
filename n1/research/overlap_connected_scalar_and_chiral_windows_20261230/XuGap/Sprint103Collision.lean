import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite marked histories. Q and Z run down from the fine end, V is lifted
from zero, then the whole marked input feeds the nonlinear map. The polynomial
loss is allowed to grow. All costs use the enlarged radii at their own levels. -/
noncomputable section
namespace XuGap.Sprint103

/-- J is the full linear cost, Z is the removed pair reading, V its ancestor
correction, H the actual degree-two cost, R the remaining nonscalar cost.
W counts extracted scalars of external degree at least two. -/
structure Costs where
  J : ℕ → ℝ
  Q : ℕ → ℝ
  Z : ℕ → ℝ
  V : ℕ → ℝ
  H : ℕ → ℝ
  R : ℕ → ℝ
  W : ℕ → ℝ
  p : ℕ → ℝ

def Costs.G (c : Costs) (s : ℕ) := c.J s + c.H s + c.R s

/-- The hypotheses are single-step estimates, including those that only
apply in the domain of convergence. The backward and forward endpoints
are at different resolutions. Constants j, P include the linear radius
and the ceiling on the rescaled polynomial loss respectively. -/
structure Chain (c : Costs) (N : ℕ) (q j P D B : ℝ) : Prop where
  q0 : 0 < q
  q1 : q ≤ 1
  j0 : 0 ≤ j
  P0 : 0 ≤ P
  D0 : 0 ≤ D
  B0 : 0 ≤ B
  small : 2 * P * j ≤ 1 / 2
  close : (1 + D) * (2 * P * j^2) + 8 * P * j^2 ≤ j
  pos : ∀ s ≤ N, 0 ≤ c.J s ∧ 0 ≤ c.Q s ∧ 0 ≤ c.Z s ∧ 0 ≤ c.G s
  lin : ∀ s ≤ N, c.J s ≤ j * q^s
  loss : ∀ s < N, 0 ≤ c.p s ∧ c.p s * q^s ≤ P
  pairEnd : c.Q N + c.Z N = 0
  pair : ∀ s < N, c.Q s + c.Z s ≤ c.Q (s+1) / 2 + c.p s * c.J (s+1)^2
  liftStart : c.V 0 = 0
  liftStep : ∀ s < N, c.V (s+1) ≤ q / 2 * (c.V s + c.Z s)
  actual : ∀ s ≤ N, c.H s ≤ c.Q s + D * c.V s
  remEnd : c.R N = 0
  remStep : ∀ s < N, c.p s * c.G (s+1) ≤ 1 / 2 →
    c.R s ≤ c.R (s+1) / 2 + c.p s * c.G (s+1)^2
  extract : ∀ s < N, c.p s * c.G (s+1) ≤ 1 / 2 →
    c.W s ≤ B * (c.H (s+1) + c.R (s+1)) + c.p s * c.G (s+1)^2

namespace Chain
variable {c : Costs} {N : ℕ} {q j P D B : ℝ} (h : Chain c N q j P D B)
include h

theorem shift {s : ℕ} {A : ℝ} (ha : 0 ≤ A) : A * q^(s+1) ≤ A * q^s := by
  have hq := h.q0
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h.q1

theorem birth {s : ℕ} (hs : s < N) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hi : x ≤ a * q^(s+1)) : c.p s * x ≤ P * a ∧ c.p s * x^2 ≤ P * a^2 * q^s := by
  have hx' := hi.trans (h.shift ha)
  have hp := h.loss s hs
  have hb : c.p s * x ≤ P * a := calc
    _ ≤ c.p s * (a * q^s) := mul_le_mul_of_nonneg_left hx' hp.1
    _ = c.p s * q^s * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.2 ha
  refine ⟨hb, ?_⟩
  rw [sq, ← mul_assoc]
  have hP := h.P0
  exact (mul_le_mul hb hx' hx (by positivity)).trans_eq (by ring)

theorem pairBound {s : ℕ} (hs : s ≤ N) :
    c.Q s + c.Z s ≤ 2 * P * j^2 * q^s := by
  have hq := h.q0
  have hp := h.P0
  induction hs using Nat.decreasingInduction with
  | self => rw [h.pairEnd]; positivity
  | of_succ s hs ih =>
    have hp1 := h.pos (s+1) hs
    have ht := h.shift (s := s) (A := 2 * P * j^2) (by positivity)
    have hb := (h.birth hs hp1.1 h.j0 (h.lin _ hs)).2
    linarith only [h.pair s hs, hp1.2.2.1, ih, ht, hb]

theorem liftBound {s : ℕ} (hs : s ≤ N) : c.V s ≤ 2 * P * j^2 * q^s := by
  have hp := h.P0
  have hq := h.q0
  induction s with
  | zero => rw [h.liftStart]; positivity
  | succ s ih =>
    have ht := Nat.le_of_succ_le hs
    have hz : c.Z s ≤ 2 * P * j^2 * q^s :=
      (le_add_of_nonneg_left (h.pos s ht).2.1).trans (h.pairBound ht)
    exact (h.liftStep s hs).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (ih ht) hz)
        (show 0 ≤ q / 2 by positivity)).trans_eq (by ring))

theorem actualBound {s : ℕ} (hs : s ≤ N) :
    c.H s ≤ (1 + D) * (2 * P * j^2) * q^s := by
  have hQ := (le_add_of_nonneg_right (h.pos s hs).2.2.1).trans (h.pairBound hs)
  exact (h.actual _ hs).trans ((add_le_add hQ
    (mul_le_mul_of_nonneg_left (h.liftBound hs) h.D0)).trans_eq (by ring))

theorem reentry {s : ℕ} (hs : s ≤ N) :
    c.R s ≤ 8 * P * j^2 * q^s ∧ c.G s ≤ 2 * j * q^s := by
  have hq := h.q0
  have hp := h.P0
  have hj := h.j0
  have join : ∀ i ≤ N, c.R i ≤ 8 * P * j^2 * q^i → c.G i ≤ 2 * j * q^i := by
    intro i hi hr
    have hc := mul_le_mul_of_nonneg_right h.close (pow_nonneg hq.le i)
    unfold Costs.G
    linarith only [h.lin _ hi, h.actualBound hi, hr, hc]
  induction hs using Nat.decreasingInduction with
  | self =>
    have hr : c.R N ≤ 8 * P * j^2 * q^N := by rw [h.remEnd]; positivity
    exact ⟨hr, join N le_rfl hr⟩
  | of_succ s hs ih =>
    have hb := h.birth hs (h.pos _ hs).2.2.2 (by positivity) ih.2
    have ht := h.shift (s := s) (A := 8 * P * j^2) (by positivity)
    have he := h.remStep s hs (hb.1.trans (by linarith only [h.small]))
    have hr : c.R s ≤ 8 * P * j^2 * q^s := by
      linarith only [he, hb.2, ih.1, ht]
    exact ⟨hr, join _ (Nat.le_of_succ_le hs) hr⟩

theorem scalar {s : ℕ} (hs : s < N) :
    c.W s ≤ (B * ((1 + D) * (2 * P * j^2) + 8 * P * j^2) + 4 * P * j^2) * q^s := by
  have hp := h.P0
  have hj := h.j0
  have hd := h.D0
  have hr := h.reentry hs
  have hb := h.birth hs (h.pos _ hs).2.2.2 (by positivity) hr.2
  have he := h.extract s hs (hb.1.trans (by linarith only [h.small]))
  have hm := (h.actualBound hs).trans (h.shift (by positivity))
  have hn := hr.1.trans (h.shift (by positivity))
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hm hn) h.B0)
    hb.2).trans_eq (by ring))

end Chain
end XuGap.Sprint103
end

#print axioms XuGap.Sprint103.Chain.shift
#print axioms XuGap.Sprint103.Chain.birth
#print axioms XuGap.Sprint103.Chain.pairBound
#print axioms XuGap.Sprint103.Chain.liftBound
#print axioms XuGap.Sprint103.Chain.actualBound
#print axioms XuGap.Sprint103.Chain.reentry
#print axioms XuGap.Sprint103.Chain.scalar
