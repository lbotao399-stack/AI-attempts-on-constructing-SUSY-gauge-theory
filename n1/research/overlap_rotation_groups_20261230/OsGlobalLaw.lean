import OsRatio

/-!
# Global multiplication and uniqueness from local increments on a connected group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K}
variable [IsTopologicalGroup G] [PreconnectedSpace G]

theorem product_of_increment {F : G → K} (h1 : F 1 = 1)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, F y = F x * f (x⁻¹ * y)) (a b : G) :
    F (a*b) = F a * F b := by
  have k (x : G) : ∀ᶠ y in 𝓝 x, F (a*y) = F (a*x) * f (x⁻¹*y) := by
    have c : Continuous (fun y : G => a * y) := continuous_const.mul continuous_id
    filter_upwards [c.continuousAt.eventually (h (a*x))] with y hy
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hy
  have r := same_increment (a := fun y => F (a*y)) (d := fun x y => f (x⁻¹*y)) k h b 1
  rw [mul_one, h1, inv_one, mul_one] at r
  exact mul_inv_eq_iff_eq_mul.mp r

theorem global_hom_unique {A B : G →* K} (h : (fun g => A g) =ᶠ[𝓝 1] fun g => B g) :
    A = B := by
  have k (x : G) : ∀ᶠ y in 𝓝 x, A y = A x * B (x⁻¹ * y) := by
    have c : Continuous (fun y : G => x⁻¹ * y) := continuous_const.mul continuous_id
    have h' : ∀ᶠ z in 𝓝 (x⁻¹ * x), A z = B z := by rw [inv_mul_cancel]; exact h
    filter_upwards [c.continuousAt.eventually h'] with y hy
    rw [← hy, ← map_mul, mul_inv_cancel_left]
  have m (x : G) : ∀ᶠ y in 𝓝 x, B y = B x * B (x⁻¹ * y) :=
    Eventually.of_forall fun y => by rw [← map_mul, mul_inv_cancel_left]
  ext x
  have r := same_increment (a := fun y => A y) (b := fun y => B y)
    (d := fun z y => B (z⁻¹*y)) k m x 1
  rw [map_one,map_one,inv_one,one_mul] at r
  exact mul_inv_eq_one.mp r

#print axioms OsReflection.product_of_increment
#print axioms OsReflection.global_hom_unique
end OsReflection
