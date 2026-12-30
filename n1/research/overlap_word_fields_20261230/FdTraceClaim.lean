import FdTraceSpace
import FdTraceGrid

/-!
# A spatial word kernel with the lattice estimate of the sharp-time theorem
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}

def traceKernel (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Kernel T I where
  toFun V := (J V).comp planeRestrict.toLinearMap
  map_add' := by
    intro V U
    refine LinearMap.ext fun f => ?_
    simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply]
  map_smul' := by
    intro c V
    refine LinearMap.ext fun f => ?_
    simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_apply,RingHom.id_apply]

def SpatialStar (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  ∀ V (g h : SchwartzMap (Fin 3 → ℝ) ℂ), HasCompactSupport g →
    (∀ x, h x = conj (g x)) → ∀ i j, J V g j i = conj (J (T.star V) h i j)

def SpatialMove (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  ∀ x : Fin 3 → ℝ, ∃ a : I → I, (∀ i, E (a i) = T.U.move (planeEmbed x) (E i)) ∧
    ∀ V (g h : SchwartzMap (Fin 3 → ℝ) ℂ), HasCompactSupport g →
      (∀ y, h (y+x) = g y) → ∀ i j, J V h (a j) (a i) = J V g j i

def SpatialBound (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  ∀ V, ∃ (j N m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (g : SchwartzMap (Fin 3 → ℝ) ℂ) x y,
    ‖OsReflection.form (J V g) y x‖ ≤ C * gridMass j g *
      ‖(T.U.energy N (read E x) : T.H)‖ * ‖(T.U.energy m (read E y) : T.H)‖

def RestrictClaim : Prop :=
  ∀ j, ∃ (C : ℝ) (P : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ f : Test,
    Summable (cellPeak j (planeRestrict f)) ∧ 0 ≤ gridMass j (planeRestrict f) ∧
      gridMass j (planeRestrict f) ≤ C * P.sup (schwartzSeminormFamily ℂ E4 ℂ) f

def SpatialClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ),
    T.U.SpectrumIn forwardCone → Core T (Submodule.span ℂ (Set.range E)) →
    SpatialBound E J → SpatialStar J → SpatialMove E J →
    ∃! A : MatrixForm T, Matches E (traceKernel J) A ∧ SharpBound A ∧
      ∃! F : OperatorField T, PlaneField E A F

#print axioms FieldReconstruction.traceKernel
#print axioms FieldReconstruction.SpatialStar
#print axioms FieldReconstruction.SpatialMove
#print axioms FieldReconstruction.SpatialBound
#print axioms FieldReconstruction.RestrictClaim
#print axioms FieldReconstruction.SpatialClaim
end FieldReconstruction
