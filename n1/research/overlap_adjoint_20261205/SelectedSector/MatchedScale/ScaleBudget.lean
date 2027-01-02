import SelectedSector.ScaleDelay

/-! Use the radii of the original comparison sequence, including
the shift K at the coarse end. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948

variable {x ell C : ℝ} {K : ℕ} (A : Delayed x ell C K)
include A

theorem Delayed.at_level (j : ℕ) : x ≤ x+j*ell :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) A.step.le)

theorem Delayed.full (j : ℕ) :
    400 * correction C (x+j*ell) * Z (x+(j+1:ℕ)*ell)^32 ≤ ell := by
  rw [show x+(j+1:ℕ)*ell = x+j*ell+ell by push_cast; ring]
  exact A.budget _ (A.at_level j)

theorem Delayed.nonneg (j : ℕ) : 0 ≤ correction C (x+j*ell) :=
  div_nonneg A.price (Real.exp_pos _).le

theorem Delayed.all_budget :
    let r := fun s : ℕ => radius (x+s*ell)
    let d := fun s : ℕ => correction C (x+s*ell)
    (∀ s, 0 < r s) ∧ (∀ i j, i ≤ j → r i ≤ r j) ∧
    (∀ s, ∑ j ∈ Finset.range s, d j ≤ (r s-r 0)/4) ∧
    (∀ s, ∑ j ∈ Finset.range s, d j/r (j+1) ≤ 1/400) :=
  ActualU03BudgetAssembly948.actual_budget x ell A.pos A.step A.start _ A.nonneg A.full

theorem Delayed.widths (s : ℕ) :
    radius (x+(K+s:ℕ)*ell) ≤ 2*radius (x+s*ell) := by
  have hx := A.pos.trans_le (A.at_level s)
  have ha : x+s*ell ≤ x+(K+s:ℕ)*ell := by
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) A.step.le]
  have hb : x+(K+s:ℕ)*ell ≤ 2*(x+s*ell) := by
    push_cast
    linarith only [A.shift,A.at_level s]
  have hz : Z x ≤ Z (x+s*ell) := add_le_add_left (Real.log_le_log A.pos (A.at_level s)) 1
  have hm : Z (x+s*ell) ≤ Z (x+(K+s:ℕ)*ell) :=
    add_le_add_left (Real.log_le_log hx ha) 1
  have hp : 0 < Z (x+s*ell) := by linarith only [hz,A.start]
  rw [radius,radius,← mul_div_assoc]
  exact div_le_div₀ (by positivity) hb (by positivity) (pow_le_pow_left₀ hp.le hm _)

theorem Delayed.quarter (s : ℕ) : radius (x+s*ell) ≤ (x+s*ell)/4 := by
  have hx := A.pos.trans_le (A.at_level s)
  have hz : Z x ≤ Z (x+s*ell) := add_le_add_left (Real.log_le_log A.pos (A.at_level s)) 1
  have hp : 4 ≤ Z (x+s*ell) ^ 30 :=
    le_trans (show (4:ℝ) ≤ Z (x+s*ell) by linarith only [hz,A.start])
      (le_self_pow₀ (by linarith only [hz,A.start]) (by decide))
  exact div_le_div_of_nonneg_left hx.le (by norm_num) hp

#print axioms XuGap.SelectedSector.Delayed.at_level
#print axioms XuGap.SelectedSector.Delayed.full
#print axioms XuGap.SelectedSector.Delayed.nonneg
#print axioms XuGap.SelectedSector.Delayed.all_budget
#print axioms XuGap.SelectedSector.Delayed.widths
#print axioms XuGap.SelectedSector.Delayed.quarter
end XuGap.SelectedSector
