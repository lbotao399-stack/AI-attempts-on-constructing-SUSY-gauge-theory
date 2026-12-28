import HeldNorm

/-!
# The exponential and all compatible subfamilies at fixed repair tags
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

def fullSeries (P : WordSum n) (k : ℕ) := wordUnit n ++ extraSeries P k

theorem factorial_sum (P : WordSum n) (k : ℕ) :
    wordCost 1 (fullSeries P k) =
      ∑ j ∈ range (k+1), wordCost 1 P ^ j / (j.factorial:ℝ) := by
  unfold fullSeries
  induction k with
  | zero => simp [wordCost_append,wordCost_unit,extraSeries,show wordCost (n:=n) 1 [] = 0 from rfl]
  | succ k ih =>
    rw [wordCost_append] at ih ⊢
    rw [sum_range_succ,series_cost,←add_assoc,ih,div_eq_mul_inv]
    congr 1
    ring

theorem full_bound (P : WordSum n) (k : ℕ) :
    wordCost 1 (fullSeries P k) ≤ Real.exp (wordCost 1 P) :=
  (factorial_sum P k).trans_le (Real.sum_le_exp_of_nonneg (wordCost_pos zero_le_one P) _)

variable {ι : Type} (P : ι → WordSum n)

def pack : List ι → (List ι → Bool) → WordSum n
  | [],ok => if ok [] then wordUnit n else []
  | i::l,ok => pack l ok ++ wordTimes (P i) (pack l (fun s => ok (i::s)))

def hitCost (l : List ι) : ℝ := (l.map fun i => wordCost 1 (P i)).sum

theorem packing_cost (l : List ι) (ok : List ι → Bool) :
    wordCost 1 (pack P l ok) ≤ Real.exp (hitCost P l) := by
  induction l generalizing ok with
  | nil =>
    simp only [pack,hitCost,List.map_nil,List.sum_nil,Real.exp_zero]
    split
    · rw [wordCost_unit]
    exact zero_le_one
  | cons i l ih =>
    rw [pack,wordCost_append,wordCost_mul,show hitCost P (i::l) = wordCost 1 (P i)+hitCost P l from rfl,
      Real.exp_add]
    refine (add_le_add (ih ok) (mul_le_mul_of_nonneg_left
      (ih fun s => ok (i::s)) (wordCost_pos zero_le_one _))).trans ?_
    rw [add_comm,←add_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

theorem regular_gas (l : List ι) (ok : List ι → Bool) (R : WordSum n) (k : ℕ) :
    wordCost 1 (wordTimes (fullSeries R k) (pack P l ok)) ≤
      Real.exp (wordCost 1 R + hitCost P l) := by
  rw [Real.exp_add,wordCost_mul]
  exact mul_le_mul (full_bound _ _) (packing_cost P l ok)
    (wordCost_pos zero_le_one _) (Real.exp_pos _).le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.factorial_sum
#print axioms XuGap.MagneticGrid.full_bound
#print axioms XuGap.MagneticGrid.packing_cost
#print axioms XuGap.MagneticGrid.regular_gas
