import WordProduct

/-!
# A uniform bound for every partial exponential of the unmarked interaction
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

def wordScale (z : ℂ) (P : WordSum n) : WordSum n :=
  P.map fun w => (z*w.1,w.2)

def wordPower (P : WordSum n) : ℕ → WordSum n
  | 0 => wordUnit n
  | k+1 => wordTimes P (wordPower P k)

/-- The nonconstant part, with the original factorial. -/
def extraSeries (P : WordSum n) : ℕ → WordSum n
  | 0 => []
  | k+1 => extraSeries P k ++
      wordScale ((Nat.factorial (k+1) : ℂ)⁻¹) (wordPower P (k+1))

theorem scale_cost (r : ℝ) (z : ℂ) (P : WordSum n) :
    wordCost r (wordScale z P) = ‖z‖ * wordCost r P := by
  induction P with
  | nil => simp [wordScale,wordCost]
  | cons w P ih =>
    change wordWeight r (z*w.1,w.2) + wordCost r (wordScale z P) =
      ‖z‖ * (wordWeight r w + wordCost r P)
    rw [mul_add,ih]
    simp [wordWeight,norm_mul,mul_assoc]

theorem power_cost (r : ℝ) (P : WordSum n) (k : ℕ) :
    wordCost r (wordPower P k) = wordCost r P ^ k := by
  induction k with
  | zero => rw [wordPower,wordCost_unit,pow_zero]
  | succ k ih => rw [wordPower,wordCost_mul,ih,pow_succ']

theorem series_cost (r : ℝ) (P : WordSum n) (k : ℕ) :
    wordCost r (extraSeries P (k+1)) =
    wordCost r (extraSeries P k) +
      (Nat.factorial (k+1) : ℝ)⁻¹ * wordCost r P ^ (k+1) := by
  rw [extraSeries,wordCost_append,scale_cost,norm_inv,power_cost,Complex.norm_natCast]

theorem series_tail {r : ℝ} (p : 0 ≤ r) (P : WordSum n)
    (h : wordCost r P ≤ 1/2) (k : ℕ) :
    wordCost r (extraSeries P k) ≤ 2*wordCost r P - 2*wordCost r P^(k+1) := by
  have a := wordCost_pos p P
  induction k with
  | zero => simp [extraSeries,wordCost]
  | succ k ih =>
    have b : (Nat.factorial (k+1) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (k+1))
    rw [series_cost,pow_succ (wordCost r P) (k+1)]
    linarith only [ih,mul_le_mul_of_nonneg_right b (pow_nonneg a (k+1)),
      mul_le_mul_of_nonneg_left h (pow_nonneg a (k+1))]

theorem extra_cost {r : ℝ} (p : 0 ≤ r) (P : WordSum n)
    (h : wordCost r P ≤ 1/2) (k : ℕ) :
    wordCost r (extraSeries P k) ≤ 2*wordCost r P :=
  (series_tail p P h k).trans (sub_le_self _ (mul_nonneg (by norm_num)
    (pow_nonneg (wordCost_pos p P) _)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.scale_cost
#print axioms XuGap.MagneticGrid.power_cost
#print axioms XuGap.MagneticGrid.series_cost
#print axioms XuGap.MagneticGrid.series_tail
#print axioms XuGap.MagneticGrid.extra_cost
