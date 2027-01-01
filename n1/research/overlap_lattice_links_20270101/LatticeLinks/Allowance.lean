import LatticeLinks.Plaquette

/-! Error allocated to a fixed ordered pair during one round. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

def factor (m : ℕ) (i : Fin 4) : ℝ := if i.val < m then 1/3 else 1

def allowance (b : ℝ) (m : ℕ) (i j : Fin 4) : ℝ :=
  b/120 * factor m i * factor m j + m*b/4608

variable {b : ℝ} {m : ℕ} {i j μ : Fin 4}

theorem start_allowance (b : ℝ) (i j : Fin 4) : allowance b 0 i j = b/120 := by
  simp [allowance,factor]

theorem end_allowance (hb : 0 ≤ b) (i j : Fin 4) :
    allowance b 4 i j ≤ (b/4)/120 := by
  unfold allowance factor
  rw [if_pos i.isLt,if_pos j.isLt]
  push_cast
  linarith

theorem within (hb : 0 ≤ b) (hm : m ≤ 4) (i j : Fin 4) :
    allowance b m i j ≤ b/96 := by
  have n : (m:ℝ) ≤ 4 := by exact_mod_cast hm
  unfold allowance factor
  split_ifs <;> linarith [mul_le_mul_of_nonneg_right n hb]

theorem other_factor (h : μ.val = m) (hi : i ≠ μ) :
    factor (m+1) i = factor m i := by
  have q : i.val ≠ m := fun e => hi (Fin.ext (e.trans h.symm))
  unfold factor
  split_ifs <;> first | rfl | omega

theorem longitudinal (hb : 0 ≤ b) (h : μ.val = m) (hj : j ≠ μ) :
    allowance b m μ j / 3 + b/4608 ≤ allowance b (m+1) μ j := by
  unfold allowance
  rw [other_factor h hj, show factor (m+1) μ = 1/3 by simp [factor,h],
    show factor m μ = 1 by simp [factor,h]]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hb]

theorem allowance_swap (b : ℝ) (m : ℕ) (i j : Fin 4) :
    allowance b m i j = allowance b m j i := by
  unfold allowance
  ring

theorem lateral (b : ℝ) (h : μ.val = m) (hi : i ≠ μ) (hj : j ≠ μ) :
    allowance b m i j + b/4608 = allowance b (m+1) i j := by
  unfold allowance
  rw [other_factor h hi,other_factor h hj]
  push_cast
  ring

end LatticeLinks

#print axioms LatticeLinks.start_allowance
#print axioms LatticeLinks.end_allowance
#print axioms LatticeLinks.within
#print axioms LatticeLinks.other_factor
#print axioms LatticeLinks.longitudinal
#print axioms LatticeLinks.allowance_swap
#print axioms LatticeLinks.lateral
