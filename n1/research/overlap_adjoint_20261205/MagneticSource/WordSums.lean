import PairSum

/-!
# Ordered products and weighted variation before evaluation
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

abbrev WordSum (n : ℕ) := List (ℂ × List (Source n))

def wordWeight (r : ℝ) (z : ℂ × List (Source n)) :=
  ‖z.1‖ * (r^z.2.length * wordSize z.2)

def wordCost (r : ℝ) (P : WordSum n) := (P.map (wordWeight r)).sum

def wordTimes (P Q : WordSum n) : WordSum n :=
  P.flatMap fun p => Q.map fun q => (p.1*q.1,p.2++q.2)

def wordUnit (n : ℕ) : WordSum n := [(1,[])]

theorem wordCost_pos {r : ℝ} (p : 0 ≤ r) (P : WordSum n) : 0 ≤ wordCost r P := by
  induction P with
  | nil => exact le_rfl
  | cons z P ih =>
    exact add_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg p _) (wordSize_nonneg _))) ih

theorem wordCost_append (r : ℝ) (P Q : WordSum n) :
    wordCost r (P++Q) = wordCost r P + wordCost r Q := by
  simp [wordCost]

theorem wordCost_unit (r : ℝ) (n : ℕ) : wordCost r (wordUnit n) = 1 := by
  simp [wordCost,wordUnit,wordWeight,wordSize]

theorem wordWeight_mul (r : ℝ) (p q : ℂ × List (Source n)) :
    wordWeight r (p.1*q.1,p.2++q.2) = wordWeight r p * wordWeight r q := by
  simp only [wordWeight,wordSize,norm_mul,List.length_append,pow_add,List.map_append,
    List.prod_append]
  ring

theorem wordCost_row (r : ℝ) (p : ℂ × List (Source n)) (Q : WordSum n) :
    wordCost r (Q.map fun q => (p.1*q.1,p.2++q.2)) = wordWeight r p * wordCost r Q := by
  induction Q with
  | nil => simp [wordCost]
  | cons q Q ih =>
    rw [List.map_cons]
    change wordWeight r _ + _ = _ * (wordWeight r q + wordCost r Q)
    rw [mul_add,wordWeight_mul]
    exact congrArg (_ + ·) ih

theorem wordCost_mul (r : ℝ) (P Q : WordSum n) :
    wordCost r (wordTimes P Q) = wordCost r P * wordCost r Q := by
  induction P with
  | nil => simp [wordTimes,wordCost]
  | cons p P ih =>
    rw [wordTimes,List.flatMap_cons,wordCost_append,wordCost_row]
    change _ + wordCost r (wordTimes P Q) = (wordWeight r p + wordCost r P)*_
    rw [add_mul,ih]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.wordCost_pos
#print axioms XuGap.MagneticGrid.wordCost_append
#print axioms XuGap.MagneticGrid.wordCost_unit
#print axioms XuGap.MagneticGrid.wordWeight_mul
#print axioms XuGap.MagneticGrid.wordCost_row
#print axioms XuGap.MagneticGrid.wordCost_mul
