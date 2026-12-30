import TwistedVacuum.Algebra

/-! Complex bilinearity of the anticommutator, before taking matrix elements. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def ac (X Y : A) : A := X * Y + Y * X

omit [NormedAlgebra ℂ A] in
theorem ac_add (X Y Z : A) : ac (X + Y) Z = ac X Z + ac Y Z := by
  simp only [ac,add_mul,mul_add]
  abel

omit [NormedAlgebra ℂ A] in
theorem add_ac (X Y Z : A) : ac X (Y + Z) = ac X Y + ac X Z := by
  simp only [ac,add_mul,mul_add]
  abel

theorem ac_scale (c : ℂ) (X Y : A) : ac (c • X) Y = c • ac X Y := by
  rw [ac,ac,smul_mul_assoc,mul_smul_comm,smul_add]

theorem scale_ac (c : ℂ) (X Y : A) : ac X (c • Y) = c • ac X Y := by
  rw [ac,ac,mul_smul_comm,smul_mul_assoc,smul_add]

omit [NormedAlgebra ℂ A] in
theorem ac_sum {J : Type} [Fintype J] (f : J → A) (Y : A) :
    ac (∑ j, f j) Y = ∑ j, ac (f j) Y := by
  simp only [ac,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]

omit [NormedAlgebra ℂ A] in
theorem sum_ac {J : Type} [Fintype J] (X : A) (f : J → A) :
    ac X (∑ j, f j) = ∑ j, ac X (f j) := by
  simp only [ac,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem ac_letter {Q : Type} [DecidableEq Q] {F : Fermions Q A} {r : Q → Bool}
    (h : Filled F r) (u v : Letter Q) :
    ac (letter F u) (letter F v) = contraction u v • (1 : A) := h.car u v

#print axioms PairedWords.ac
#print axioms PairedWords.ac_add
#print axioms PairedWords.add_ac
#print axioms PairedWords.ac_scale
#print axioms PairedWords.scale_ac
#print axioms PairedWords.ac_sum
#print axioms PairedWords.sum_ac
#print axioms PairedWords.ac_letter

end PairedWords
end
