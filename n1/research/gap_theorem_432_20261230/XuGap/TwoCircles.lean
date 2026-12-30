import XuGap.SpinRay

/-!
# Two-circle interpolation in any complex module

Symmetry of the dotted slots is unnecessary. We recover their
diagonal, including its mixed coefficient.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

abbrev SpinForm (Y : Type*) [AddCommGroup Y] [Module ℂ Y] :=
  WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y

theorem opposite_points (a : ℂ) (ha : a ≠ 0) (x y : Y)
    (h : a • x + a^2 • y = 0) (g : (-a) • x + (-a)^2 • y = 0) :
    x = 0 ∧ y = 0 := by
  have h₁ : (2*a) • x = 0 := by linear_combination (norm := module) h - g
  have h₂ : (2*a^2) • y = 0 := by linear_combination (norm := module) h + g
  exact ⟨(smul_eq_zero.mp h₁).resolve_left (mul_ne_zero two_ne_zero ha),
    (smul_eq_zero.mp h₂).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha))⟩

theorem two_lines (A : SpinForm Y) (u v z w : WeylPair)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : A u z z = 0) (hv : A v w w = 0)
    (p : A (u + a • v) (z + a • w) (z + a • w) = 0)
    (q : A (u + (-a) • v) (z + (-a) • w) (z + (-a) • w) = 0)
    (r : A (u + b • v) (z + (-b) • w) (z + (-b) • w) = 0)
    (s : A (u + (-b) • v) (z + b • w) (z + b • w) = 0) :
    ∀ x y f g : ℂ, A (x • u + y • v) (f • z + g • w) (f • z + g • w) = 0 := by
  let X := A u z w + A u w z
  let Z := A v z w + A v w z
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hu,hv] at p q r s
  obtain ⟨m,n⟩ := opposite_points a ha (A v z z + X) (A u w w + Z)
    (by unfold X Z; linear_combination (norm := module) p)
    (by unfold X Z; linear_combination (norm := module) q)
  obtain ⟨i,j⟩ := opposite_points b hb (A v z z - X) (A u w w - Z)
    (by unfold X Z; linear_combination (norm := module) r)
    (by unfold X Z; linear_combination (norm := module) s)
  intro x y f g
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hu,hv]
  unfold X at m i
  unfold Z at n j
  linear_combination (norm := module)
    ((y*f^2+x*f*g)/2) • m + ((y*f^2-x*f*g)/2) • i +
    ((x*g^2+y*f*g)/2) • n + ((x*g^2-y*f*g)/2) • j

end XuGap
