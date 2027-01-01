import TargetGradedClusters.Final

/-! Elementary operations on the ordered subword algebra, using the original parity and shuffle signs. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem smul_conv (F G : Table J) (z : ℂ) :
    conv p (z • F) G = z • conv p F G := by
  funext s
  simp only [conv,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem conv_zero (F : Table J) : conv p F 0 = 0 := by ext; simp [conv]

theorem zero_conv (F : Table J) : conv p 0 F = 0 := by ext; simp [conv]

theorem neg_conv (F G : Table J) : conv p (-F) G = - conv p F G := by
  simpa using smul_conv p F G (-1)

theorem conv_neg (F G : Table J) : conv p F (-G) = - conv p F G := by
  simpa using conv_smul p F G (-1)

theorem unit_even : Pure p unitTable := by
  intro s h
  by_cases w : s = ∅
  · simp [w,parity]
  exact (h (by simp [unitTable,w])).elim

omit [LinearOrder J] in
theorem even_neg {F : Table J} (h : Pure p F) : Pure p (-F) := by
  intro s z
  exact h _ (by simpa using z)

omit [LinearOrder J] in
theorem even_sum {F G : Table J} (a : Pure p F) (b : Pure p G) : Pure p (F+G) := by
  intro s w
  by_cases h : F s = 0
  · exact b s (by simpa [h] using w)
  exact a s h

omit [LinearOrder J] in
theorem even_scale {F : Table J} (h : Pure p F) (z : ℂ) : Pure p (z • F) :=
  fun s w => h s fun e => w (by simp [e])

theorem even_power {F : Table J} (h : Pure p F) (n : ℕ) : Pure p (power p F n) := by
  induction n with
  | zero => exact unit_even p
  | succ n ih => exact pure_conv p h ih

end
end TargetWardExponential

#print axioms TargetWardExponential.smul_conv
#print axioms TargetWardExponential.conv_zero
#print axioms TargetWardExponential.zero_conv
#print axioms TargetWardExponential.neg_conv
#print axioms TargetWardExponential.conv_neg
#print axioms TargetWardExponential.unit_even
#print axioms TargetWardExponential.even_neg
#print axioms TargetWardExponential.even_sum
#print axioms TargetWardExponential.even_scale
#print axioms TargetWardExponential.even_power
