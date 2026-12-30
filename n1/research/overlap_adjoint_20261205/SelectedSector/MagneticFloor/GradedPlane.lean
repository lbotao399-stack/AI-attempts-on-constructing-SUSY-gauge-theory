import Mathlib

/-! Gram plane §2. Reflection acts multiplicatively and conjugates
scalars. The two half-algebra maps below need only be real-linear.
Use the actual sign on crossing two odd operators. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {A B : Type*} [Ring A] [Algebra ℝ A] [NormedRing B] [Algebra ℂ B]
    [NormedAlgebra ℝ B]

structure GradedPlane (A B : Type*) [Ring A] [Algebra ℝ A] [NormedRing B]
    [NormedAlgebra ℝ B] where
  degree : Bool → Submodule ℝ A
  unity : (1:A) ∈ degree false
  product : ∀ {p q x y}, x ∈ degree p → y ∈ degree q → x*y ∈ degree (xor p q)
  left : A →ₐ[ℝ] B
  right : A →ₐ[ℝ] B
  cross : ∀ {p q x y}, x ∈ degree p → y ∈ degree q →
    right x * left y = if p && q then -(left y * right x) else left y * right x

variable (P : GradedPlane A B)

def GradedPlane.square (p : Bool) (x : A) : B :=
  if p then Complex.I • (P.left x * P.right x) else P.left x * P.right x

def GradedPlane.squares : Set B := {z | ∃ p, ∃ x ∈ P.degree p, z = P.square p x}

theorem GradedPlane.multiply {p q : Bool} {x y : A} (hx : x ∈ P.degree p) (hy : y ∈ P.degree q) :
    P.square p x * P.square q y = P.square (xor p q) (x*y) := by
  have h : P.left x * P.right x * (P.left y * P.right y) =
      P.left x * ((P.right x * P.left y) * P.right y) := by simp only [mul_assoc]
  cases p <;> cases q <;>
    simp [square,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,h,P.cross hx hy] <;>
    simp only [mul_assoc]

theorem GradedPlane.unit : (1:B) ∈ P.squares :=
  ⟨false,1,P.unity,by simp [square]⟩

theorem GradedPlane.mul : ∀ x ∈ P.squares, ∀ y ∈ P.squares, x*y ∈ P.squares := by
  rintro x ⟨p,a,ha,rfl⟩ y ⟨q,b,hb,rfl⟩
  exact ⟨_,_,P.product ha hb,P.multiply ha hb⟩

theorem GradedPlane.interior {x : A} (hx : x ∈ P.degree false) (t : ℝ) :
    (1+t • P.left x) * (1+t • P.right x) ∈ P.squares := by
  refine ⟨false,_,(P.degree false).add_mem P.unity ((P.degree false).smul_mem t hx),?_⟩
  simp [square]

#print axioms XuGap.SelectedSector.GradedPlane
#print axioms XuGap.SelectedSector.GradedPlane.square
#print axioms XuGap.SelectedSector.GradedPlane.squares
#print axioms XuGap.SelectedSector.GradedPlane.multiply
#print axioms XuGap.SelectedSector.GradedPlane.unit
#print axioms XuGap.SelectedSector.GradedPlane.mul
#print axioms XuGap.SelectedSector.GradedPlane.interior
end XuGap.SelectedSector
