import GroupedPaths.NeumannInverse

/-! A direct lifted inverse plus the grouped defect correction. It is essential to estimate the defect after the cancellation with the identity. Its paths are supplied separately. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω n : Type} {α : ℝ} [Fintype n] [DecidableEq n]
    (E : Paths Ω α n n) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) (hE : E.both q)

variable (D : Paths Ω α n n) (Z : Ω → Matrix n n ℂ)
    (ha : 0 ≤ α) (eq : ∀ x, E.read x = 1 - Z x * D.read x)

def Paths.corrected (hq : 0 ≤ q) (lt : q < 1) (hE : E.both q) (D : Paths Ω α n n) :
    Paths Ω α n n := D.mul (E.remainder hq lt hE 0)

def Paths.correction (hq : 0 ≤ q) (lt : q < 1) (hE : E.both q) (D : Paths Ω α n n) :
    Paths Ω α n n := D.mul (E.remainder hq lt hE 1)

include ha eq in
theorem Paths.corrected_right (x : Ω) : Z x * (E.corrected hq lt hE D).read x = 1 := by
  rw [Paths.corrected, Paths.mul_read _ _ ha, ← Matrix.mul_assoc]
  have r := E.neumann_right hq lt hE ha x
  rw [eq, sub_sub_cancel] at r
  exact r

include ha eq in
theorem Paths.corrected_left (x : Ω) : (E.corrected hq lt hE D).read x * Z x = 1 :=
  mul_eq_one_comm.mp (E.corrected_right hq lt hE D Z ha eq x)

include ha eq in
theorem Paths.corrected_read (x : Ω) : (E.corrected hq lt hE D).read x = (Z x)⁻¹ :=
  (Matrix.inv_eq_right_inv (E.corrected_right hq lt hE D Z ha eq x)).symm

include ha eq in
theorem Paths.correction_read (x : Ω) :
    (E.correction hq lt hE D).read x = (Z x)⁻¹ - D.read x := by
  rw [← E.corrected_read hq lt hE D Z ha eq, Paths.corrected, Paths.correction,
    Paths.mul_read _ _ ha, Paths.mul_read _ _ ha, E.split_remainder hq lt hE ha x 1,
    Finset.sum_range_one, pow_zero, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]

theorem Paths.corrected_both {d : ℝ} (hd : 0 ≤ d) (hD : D.both d) :
    (E.corrected hq lt hE D).both (d/(1-q)) := by
  have pos := sub_pos.mpr lt
  have h := Paths.mul_both hd (div_nonneg (pow_nonneg hq 0) pos.le) hD
    (E.remainder_both hq lt hE 0)
  simpa only [Paths.corrected, pow_zero, mul_one_div] using h

theorem Paths.correction_both {d : ℝ} (hd : 0 ≤ d) (hD : D.both d) :
    (E.correction hq lt hE D).both (d*q/(1-q)) := by
  have pos := sub_pos.mpr lt
  have h := Paths.mul_both hd (div_nonneg (pow_nonneg hq 1) pos.le) hD
    (E.remainder_both hq lt hE 1)
  simpa only [Paths.correction, pow_one, ← mul_div_assoc] using h

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.corrected
#print axioms XuGap.GroupedPaths.Paths.correction
#print axioms XuGap.GroupedPaths.Paths.corrected_right
#print axioms XuGap.GroupedPaths.Paths.corrected_left
#print axioms XuGap.GroupedPaths.Paths.corrected_read
#print axioms XuGap.GroupedPaths.Paths.correction_read
#print axioms XuGap.GroupedPaths.Paths.corrected_both
#print axioms XuGap.GroupedPaths.Paths.correction_both
