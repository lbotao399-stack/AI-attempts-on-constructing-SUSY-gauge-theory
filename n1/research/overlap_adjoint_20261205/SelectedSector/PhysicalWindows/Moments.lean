import PhysicalWindows.Shells
import Mathlib.Analysis.SpecificLimits.Normed

/-! One summable sequence pays any fixed power of the projected torus distance. Its constants do not involve the period. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

def moment (α : ℝ) (k : ℕ) := ∑' b : ℕ, ((b:ℝ)+1)^k * Real.exp (-α*b)

variable {α : ℝ}

theorem moment_sum (ha : 0 < α) (k : ℕ) :
    Summable (fun b : ℕ => ((b:ℝ)+1)^k * Real.exp (-α*b)) := by
  have h : ‖Real.exp (-α)‖ < 1 := by
    rwa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff,neg_lt_zero]
  have p : Summable (fun n : ℕ => (((n+1 : ℕ):ℝ)^k * Real.exp (-α)^(n+1))) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^k * Real.exp (-α)^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one k h)
  refine (p.mul_right (Real.exp (-α))⁻¹).congr fun b => ?_
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,← mul_assoc]
  rw [mul_inv_cancel_right₀ (Real.exp_pos _).ne',mul_comm (-α),Real.exp_nat_mul]

theorem moment_nn (α : ℝ) (k : ℕ) : 0 ≤ moment α k :=
  tsum_nonneg fun _ => by positivity

theorem pay (ha : 0 < α) (k n : ℕ) :
    ((n:ℝ)+1)^k * Real.exp (-α*n) ≤ moment α k :=
  (moment_sum ha k).le_tsum n (fun _ _ => by positivity)

def total (l : ℕ) (α : ℝ) := 16*((l:ℝ)^4*4*3)*moment α 4

theorem total_nn (l : ℕ) (α : ℝ) : 0 ≤ total l α :=
  mul_nonneg (by positivity) (moment_nn _ _)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.moment
#print axioms XuGap.PhysicalWindows.moment_sum
#print axioms XuGap.PhysicalWindows.moment_nn
#print axioms XuGap.PhysicalWindows.pay
#print axioms XuGap.PhysicalWindows.total
#print axioms XuGap.PhysicalWindows.total_nn
