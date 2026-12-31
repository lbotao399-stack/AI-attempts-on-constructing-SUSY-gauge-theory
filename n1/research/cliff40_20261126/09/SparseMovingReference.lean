import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SparseMovingReference
/-- One actual mean Picard row budget stays below twice its forcing price. -/
theorem mean_row_reserve {u forcing nonlinear next : ℝ}
    (hf : forcing ≤ u/2) (hn : nonlinear ≤ u/2)
    (hnext : next ≤ forcing+nonlinear) : next ≤ u := by linarith

/-- Rooted nonnegative tree height recurrence: one rooted child contributes
a factor k<1, all other marked positions are in the fixed direct cost D. -/
theorem rooted_height (v : ℕ → ℝ) (D k : ℝ)
    (hD : 0 ≤ D) (hk0 : 0 ≤ k) (hk : k < 1)
    (h0 : v 0 ≤ 0) (hstep : ∀ n, v (n+1) ≤ D+k*v n) :
    ∀ n, v n ≤ D/(1-k) := by
  intro n
  have hpos : 0 < 1-k := by linarith
  induction n with
  | zero => exact h0.trans (div_nonneg hD hpos.le)
  | succ n ih =>
      calc
        v (n+1) ≤ D+k*v n := hstep n
        _ ≤ D+k*(D/(1-k)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hk0)
        _ = D/(1-k) := by
          field_simp
          ring

/-- One grouped chain with n+1 entries: mark any one root-hit occurrence;
the other n entries contribute only their absolute matched-index row price. -/
theorem grouped_chain_hits (v : ℕ → ℝ) (b h : ℝ)
    (hh : 0 ≤ h) (h0 : v 0 ≤ b)
    (hstep : ∀ n, v (n+1) ≤ b*h^(n+1)+h*v n) :
    ∀ n, v n ≤ (n+1:ℝ)*b*h^n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
      calc
        v (n+1) ≤ b*h^(n+1)+h*v n := hstep n
        _ ≤ b*h^(n+1)+h*((n+1:ℝ)*b*h^n) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hh)
        _ = ((n+1:ℕ)+1:ℝ)*b*h^(n+1) := by
          push_cast
          rw [pow_succ]
          ring

/-- Actual union support hit has at least one occurrence witness. This is
the elementary geometry used before the nonnegative marked-root sum. -/
theorem hit_union {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (s : Finset ι) (Y : ι → Finset X) (x : X)
    (hx : x ∈ s.biUnion Y) :
    ∃ i ∈ s, x ∈ Y i := (Finset.mem_biUnion.mp hx)

/-- In the four-factor reference cycle a hit in any marked factor is paid
once by its rooted budget and three unmarked incidence budgets. This
scalar reduction records the actual four positions. -/
theorem cycle_budget {B_b H_b B_S H_S B_K H_K t u v w : ℝ}
    (ht : t ≤ B_b*H_b*H_S*H_K)
    (hu : u ≤ B_b*H_b*H_S*H_K)
    (hv : v ≤ B_S*H_b^2*H_K)
    (hw : w ≤ B_K*H_b^2*H_S) :
    t+u+v+w ≤ 2*B_b*H_b*H_S*H_K+B_S*H_b^2*H_K+B_K*H_b^2*H_S := by
  linarith

#print axioms mean_row_reserve
#print axioms rooted_height
#print axioms grouped_chain_hits
#print axioms hit_union
#print axioms cycle_budget
end SparseMovingReference
