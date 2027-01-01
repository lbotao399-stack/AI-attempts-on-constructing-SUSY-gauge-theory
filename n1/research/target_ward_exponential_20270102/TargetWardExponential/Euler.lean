import TargetWardExponential.Taylor

/-! Degree differentiation costs one term. At the full cardinality one may lift the truncation by one without changing any coefficient. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem poly_degree {F : Table J} (h : Pure p F) (n : ℕ) :
    deg (poly p F (n+1)) = conv p (poly p F n) (deg F) := by
  induction n with
  | zero =>
    rw [poly_one,deg_add,deg_unit,zero_add,poly,unit_conv]
  | succ n ih =>
    rw [poly,deg_add,ih,deg_smul,deg_power p h,smul_smul,
      step_fac,poly,add_conv,smul_conv]

theorem poly_full [Fintype J] {F : Table J} (z : F ∅ = 0) :
    poly p F (Fintype.card J + 1) = expTable p F := by
  funext s
  exact poly_above p F z (Nat.le_succ _) s (card_le_univ _)

theorem exp_degree [Fintype J] {F : Table J} (z : F ∅ = 0) (h : Pure p F) :
    deg (expTable p F) = conv p (expTable p F) (deg F) := by
  rw [← poly_full p z,poly_degree p h,poly_full p z,expTable]

omit [LinearOrder J] in
theorem degree_identifies {F G : Table J} (a : F ∅ = G ∅) (h : deg F = deg G) :
    F = G := by
  funext s
  by_cases b : s = ∅
  · exact b.symm ▸ a
  have x := congrFun h s
  have q : (s.card:ℂ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr b)
  exact mul_left_cancel₀ q x

theorem log_exp [Fintype J] {F : Table J} (z : F ∅ = 0) (h : Pure p F) :
    connected p (expTable p F) = F := by
  refine degree_identifies ?_ (conv_left_cancel p (exp_one p z) ?_)
  · rw [z,connected,series_empty p (exp_one p z)]
  exact (euler p (exp_one p z) (exp_even p h)).trans (exp_degree p z h)

end
end TargetWardExponential

#print axioms TargetWardExponential.poly_degree
#print axioms TargetWardExponential.poly_full
#print axioms TargetWardExponential.exp_degree
#print axioms TargetWardExponential.degree_identifies
#print axioms TargetWardExponential.log_exp
