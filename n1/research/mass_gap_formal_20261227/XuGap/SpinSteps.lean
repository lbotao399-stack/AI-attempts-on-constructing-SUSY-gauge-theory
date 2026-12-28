import XuGap.SpinDifferential

/-!
# The three actual infinitesimal actions on an undotted symmetric power
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

theorem spinDifferential_raise (u : WeylPair) (i : Fin (m+1)) :
    spinDifferential m u (raisePath.vel u) i =
      ((m:ℂ)-i.val) * spinPower m u (stepHigher i) := by
  change spinDifferential m u ![u 1,0] i = _
  by_cases hi : i.val = m
  · simp [spinDifferential,hi]
  have e : (stepHigher i).val = i.val+1 := by
    simp [stepHigher,min_eq_left (by omega : i.val+1 ≤ m)]
  simp only [spinDifferential,spinPower,e,show m - (i.val+1) = m-i.val-1 by omega,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,add_zero,pow_succ _ i.val]
  ring

theorem spinDifferential_lower (u : WeylPair) (i : Fin (m+1)) :
    spinDifferential m u (lowerPath.vel u) i = i.val * spinPower m u (stepLower i) := by
  change spinDifferential m u ![0,u 0] i = _
  by_cases hi : i.val = 0
  · simp [spinDifferential,hi]
  have e : m - (i.val-1) = (m-i.val)+1 := by omega
  simp only [spinDifferential,spinPower,stepLower,e,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,zero_mul,zero_add,pow_succ _ (m-i.val)]
  ring

theorem spin_factor (n : ℕ) (x : ℂ) : (n:ℂ) * x^(n-1) * x = (n:ℂ) * x^n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,mul_assoc,← pow_succ]

theorem spinDifferential_cartan (u : WeylPair) (i : Fin (m+1)) :
    spinDifferential m u (cartanPath.vel u) i =
      spinLevel m i * spinPower m u i := by
  change spinDifferential m u ![(1/2:ℂ) * u 0, -(1/2:ℂ) * u 1] i = _
  simp only [spinDifferential,spinLevel,spinPower,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := spin_factor (m-i.val) (u 0)
  rw [Nat.cast_sub (by omega : i.val ≤ m)] at h
  linear_combination (u 1 ^ i.val / 2) * h - (u 0 ^ (m-i.val) / 2) * spin_factor i.val (u 1)

#print axioms XuGap.spinDifferential_raise
#print axioms XuGap.spinDifferential_lower
#print axioms XuGap.spin_factor
#print axioms XuGap.spinDifferential_cartan

end XuGap
