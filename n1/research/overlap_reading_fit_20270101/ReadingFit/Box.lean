import ReadingFit.Degree

/-! The real centered box multiplier everywhere, using its finite Fourier sum also at the removable zeros. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

abbrev Momentum := Fin 4 → ℝ

def box (M : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range M, cos (((2:ℝ)*j+1-M)*t/2)) / M

theorem box_zero (M : ℕ) [NeZero M] : box M 0 = 1 := by
  simp [box,NeZero.ne M]

theorem box_step (M j : ℕ) (t : ℝ) :
    sin ((2*((j+1:ℕ):ℝ)-M)*t/2) - sin (((2:ℝ)*j-M)*t/2) =
      2*sin (t/2)*cos (((2:ℝ)*j+1-M)*t/2) := by
  rw [Real.sin_sub_sin,Nat.cast_add,Nat.cast_one]
  congr 3 <;> ring

theorem box_mul (M : ℕ) [NeZero M] (t : ℝ) :
    M * sin (t/2) * box M t = sin (M*t/2) := by
  have e := Finset.sum_range_sub (fun j : ℕ => sin (((2:ℝ)*j-M)*t/2)) M
  simp_rw [box_step] at e
  rw [← Finset.mul_sum,Nat.cast_zero,mul_zero,zero_sub,neg_mul,neg_div,Real.sin_neg,
    show (2:ℝ)*M-M = M by ring] at e
  have u : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold box
  field_simp
  linear_combination (M:ℝ) / 2 * e

theorem box_ratio (M : ℕ) [NeZero M] (t : ℝ) (h : sin (t/2) ≠ 0) :
    box M t = sin (M*t/2) / (M * sin (t/2)) :=
  (eq_div_iff (mul_ne_zero (by exact_mod_cast NeZero.ne M) h)).mpr
    ((mul_comm _ _).trans (box_mul M t))

end ReadingFit

#print axioms ReadingFit.box_zero
#print axioms ReadingFit.box_step
#print axioms ReadingFit.box_mul
#print axioms ReadingFit.box_ratio
