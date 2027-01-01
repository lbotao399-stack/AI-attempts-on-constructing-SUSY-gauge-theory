import TargetWardExponential.Restriction

/-! Finite marked chain rule with no boundary term. Only the output subword has to miss the new letter. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
omit [Fintype J] in
theorem mark_poly {i : J} {s : Finset J} (v : i ∉ s)
    {F : Table J} (h : Pure p F) (n : ℕ) :
    mark p i (poly p F (n+1)) s = conv p (poly p F n) (mark p i F) s := by
  induction n with
  | zero =>
    rw [poly_one,poly,unit_conv,mark_add,Pi.add_apply]
    simp [mark,unitTable]
  | succ n ih =>
    rw [poly,mark_add,Pi.add_apply,ih,mark_scale,Pi.smul_apply,smul_eq_mul,
      mark_power p v h,← mul_assoc,step_fac]
    rw [poly,add_conv,smul_conv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem chain {i : J} {s : Finset J} (v : i ∉ s) {F : Table J}
    (z : F ∅ = 0) (h : Pure p F) :
    mark p i (expTable p F) s = conv p (expTable p F) (mark p i F) s := by
  have g := mark_poly p v h (Fintype.card J)
  rw [poly_full p z] at g
  exact g

theorem chain_on {i : J} {s : Finset J} (v : i ∉ s) {F : Table J}
    (z : F ∅ = 0) (h : Pure p F) :
    Agree s (mark p i (expTable p F)) (conv p (expTable p F) (mark p i F)) :=
  fun _ w => chain p (fun a => v (w a)) z h

end
end TargetWardExponential

#print axioms TargetWardExponential.mark_poly
#print axioms TargetWardExponential.chain
#print axioms TargetWardExponential.chain_on
