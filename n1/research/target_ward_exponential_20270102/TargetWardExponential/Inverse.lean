import TargetWardExponential.Euler

/-! Exponential and logarithm are mutually inverse on the normalized even part. Multiplication and cancellation are proved inside the finite algebra. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem product_degree {F G A B : Table J} (v : Pure p G)
    (a : deg F = conv p F A) (b : deg G = conv p G B) :
    deg (conv p F G) = conv p (conv p F G) (A+B) := by
  rw [deg_conv,a,b,conv_assoc,conv_swap p A G v,conv_add p (conv p F G),
    conv_assoc,conv_assoc]

theorem constant_degree {F : Table J} (a : F ∅ = 1) (z : deg F = 0) :
    F = unitTable := degree_identifies (by simpa [unitTable] using a) (z.trans deg_unit.symm)

omit [LinearOrder J] in
theorem deg_neg (F : Table J) : deg (-F) = - deg F := by
  funext s
  simp [deg]

theorem undo [Fintype J] {F : Table J} (z : F ∅ = 0) (h : Pure p F) :
    conv p (expTable p (-F)) (expTable p F) = unitTable := by
  have q : (-F) ∅ = 0 := by simp [z]
  apply constant_degree
  · rw [constant,exp_one p q,exp_one p z,one_mul]
  rw [product_degree p (exp_even p h) (exp_degree p q (even_neg p h)) (exp_degree p z h),
    deg_neg,neg_add_cancel,conv_zero]

theorem solution [Fintype J] {F A : Table J} (v : F ∅ = 1) (e : Pure p F)
    (z : A ∅ = 0) (h : Pure p A) (d : deg F = conv p F (deg A)) :
    F = expTable p A := by
  have q : (-A) ∅ = 0 := by simp [z]
  apply conv_left_cancel p (exp_one p q)
  rw [undo p z h]
  apply constant_degree
  · rw [constant,exp_one p q,v,one_mul]
  rw [product_degree p e (exp_degree p q (even_neg p h)) d,deg_neg,neg_add_cancel,conv_zero]

theorem exp_add [Fintype J] {F G : Table J} (z : F ∅ = 0) (w : G ∅ = 0)
    (h : Pure p F) (k : Pure p G) :
    expTable p (F+G) = conv p (expTable p F) (expTable p G) := by
  symm
  apply solution p _ (pure_conv p (exp_even p h) (exp_even p k)) _ (even_sum p h k)
  · rw [deg_add]
    exact product_degree p (exp_even p k) (exp_degree p z h) (exp_degree p w k)
  · rw [constant,exp_one p z,exp_one p w,one_mul]
  · simp [z,w]

end
end TargetWardExponential

#print axioms TargetWardExponential.product_degree
#print axioms TargetWardExponential.constant_degree
#print axioms TargetWardExponential.deg_neg
#print axioms TargetWardExponential.undo
#print axioms TargetWardExponential.solution
#print axioms TargetWardExponential.exp_add
