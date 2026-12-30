import XuGap.SharpLowRawStep

/-!
# A fixed-length polynomial reading on the original output

Every history uses the same number of steps. Even a failed history
has a square-root bound on the raw output coefficient. A small
filtered deficit improves it to a step-independent bound.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y]
    (A : E →ₗ[ℂ] Y) (F : E →ₗ[ℂ] E)

def iterate : ℕ → Y →ₗ[ℂ] E
  | 0 => 0
  | j+1 => adjoint A + (missing A).comp (F.comp (iterate j))

theorem iterate_zero (y : Y) : iterate A F 0 y = 0 := rfl

theorem iterate_succ (j : ℕ) (y : Y) :
    iterate A F (j+1) y = adjoint A y + missing A (F (iterate A F j y)) := rfl

def Budget (c : ℝ) : Prop :=
  ∀ z, ‖F z‖^2 - ‖A (F z)‖^2 ≤ c^2 * ‖z‖^2

variable {A F} {c : ℝ} (ha : ∀ x, ‖A x‖ ≤ ‖x‖)

include ha

theorem step_bound (j : ℕ) (y : Y) :
    let z := iterate A F j y
    ‖iterate A F (j+1) y‖^2 ≤ ‖y‖^2 + (‖F z‖^2 - ‖A (F z)‖^2) :=
  update_energy ha _ _

theorem iterate_all (hf : ∀ z, ‖F z‖ ≤ ‖z‖) (j : ℕ) (y : Y) :
    ‖iterate A F j y‖^2 ≤ j * ‖y‖^2 := by
  induction j with
  | zero => simp [iterate_zero]
  | succ j ih =>
    refine (step_bound ha _ _).trans ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (hf (iterate A F j y)) 2
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ((sub_le_self _ (sq_nonneg _)).trans (h.trans ih)) le_rfl

theorem Budget.contraction (h : Budget A F c) (hc : 0 ≤ c) (x : E) :
    ‖missing A (F x)‖ ≤ c * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  exact (missing_energy ha _).trans (h x)

theorem Budget.iterate_cap (h : Budget A F c) (hc : c^2 ≤ 1) (j : ℕ) (y : Y) :
    (1-c^2) * ‖iterate A F j y‖^2 ≤ ‖y‖^2 := by
  induction j with
  | zero => simpa only [iterate_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
      using sq_nonneg ‖y‖
  | succ j ih =>
    have hu := (step_bound ha j y).trans (add_le_add le_rfl (h _))
    refine (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg c)]

#print axioms XuGap.SharpLow.iterate
#print axioms XuGap.SharpLow.iterate_zero
#print axioms XuGap.SharpLow.iterate_succ
#print axioms XuGap.SharpLow.Budget
#print axioms XuGap.SharpLow.step_bound
#print axioms XuGap.SharpLow.iterate_all
#print axioms XuGap.SharpLow.Budget.contraction
#print axioms XuGap.SharpLow.Budget.iterate_cap

end XuGap.SharpLow
