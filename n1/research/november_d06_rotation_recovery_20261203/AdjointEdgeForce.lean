import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Algebra of the Wilson adjoint edge-force identity.
No Haar or Grassmann analytic statement is assumed to be proved here. -/
namespace D06R103EdgeForce
section Casimir
variable {R : Type*} [CommRing R]
abbrev V (R : Type*) := R × R × R
def J₁ (u : V R) : V R := (0,-u.2.2,u.2.1)
def J₂ (u : V R) : V R := (u.2.2,0,-u.1)
def J₃ (u : V R) : V R := (-u.2.1,u.1,0)
theorem adjointCasimir (u : V R) :
  J₁ (J₁ u) + J₂ (J₂ u) + J₃ (J₃ u) = -(u+u) := by
  rcases u with ⟨x,y,z⟩
  apply Prod.ext; · change 0 + -x + -x = -(x+x); ring
  apply Prod.ext
  · change -y + 0 + -y = -(y+y); ring
  · change -z + -z + 0 = -(z+z); ring
end Casimir

theorem forceQuotient {R I : Type*} [CommRing R] (s : Finset I)
    (b β : R) (cur jac jet gauge : I → R)
    (cas : ∑ i ∈ s, jac i = -(2*b)) :
    (∑ i ∈ s, ((jac i - jet i) + cur i * (-β * gauge i - cur i))) +
    (∑ i ∈ s, (β * cur i * gauge i + cur i ^ 2 + jet i)) = -(2*b) := by
  rw [← Finset.sum_add_distrib, ← cas]
  apply Finset.sum_congr rfl
  intro i hi; ring

end D06R103EdgeForce
