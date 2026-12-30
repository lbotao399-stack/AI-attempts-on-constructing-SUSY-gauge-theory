import OsClock

/-!
# The commutant of a self-adjoint operator also commutes with its regularizations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

theorem commutes_functional (a : IsSelfAdjoint A) (B : H →L[ℂ] H) (b : Commute B A)
    (f : C(spectrum ℂ A,ℂ)) : Commute B (cfcHom (R := ℂ) a.isStarNormal f) := by
  let φ := cfcHom (R := ℂ) a.isStarNormal
  have c : Continuous φ := cfcHom_continuous _
  have j : φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) = A := cfcHom_id _
  change Commute B (φ f)
  induction f using ContinuousMap.induction_on_of_compact with
  | const z =>
    change Commute B (φ (algebraMap ℂ _ z))
    rw [AlgHomClass.commutes]
    exact (Algebra.commutes z B).symm
  | id => rw [j];exact b
  | star_id => rw [map_star,j,a.star_eq];exact b
  | add f g x y => rw [map_add];exact x.add_right y
  | mul f g x y => rw [map_mul];exact x.mul_right y
  | frequently f hf =>
    have d : IsClosed {g | B * φ g = φ g * B} :=
      isClosed_eq (continuous_const.mul c) (c.mul continuous_const)
    have m : f ∈ closure {g | B * φ g = φ g * B} := mem_closure_iff_frequently.mpr hf
    rw [d.closure_eq] at m
    exact m

theorem commutes_clock (a : IsSelfAdjoint A) (B : H →L[ℂ] H) (b : Commute B A)
    (t : ℝ) : Commute B (cfc (clock t) A) := by
  rw [cfc_apply _ A a.isStarNormal (clock_continuous t).continuousOn]
  exact commutes_functional a B b _

#print axioms OsReflection.commutes_functional
#print axioms OsReflection.commutes_clock
end OsReflection
