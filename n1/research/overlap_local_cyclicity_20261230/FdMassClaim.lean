import FdTraceClaim

/-!
# The integrated spatial seminorm and the exact Hamiltonian powers of Operators (4) and (5)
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

def sliceMass (j : ℕ) (f : Test) : ℝ :=
  ∫ t, gridMass j (spatialSlice t f)

def operatorMass (j n : ℕ) (f : Test) : ℝ :=
  ∑ l ∈ Finset.range (n+1), sliceMass j ((dt 0)^[l] f)

def SliceClaim : Prop :=
  ∀ j, ∃ (C : ℝ) (P : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ f : Test,
    Continuous (fun t => gridMass j (spatialSlice t f)) ∧
    Integrable (fun t => gridMass j (spatialSlice t f)) ∧
    0 ≤ sliceMass j f ∧ sliceMass j f ≤ C * P.sup (schwartzSeminormFamily ℂ E4 ℂ) f

def GridOrder (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ)
    (V : T.L) (j N m : ℕ) (C : ℝ) : Prop :=
  ∀ (g : SchwartzMap (Fin 3 → ℝ) ℂ) x y,
    ‖OsReflection.form (J V g) y x‖ ≤ C * gridMass j g *
      ‖(T.U.energy N (read E x) : T.H)‖ * ‖(T.U.energy m (read E y) : T.H)‖

def OperatorOrder (T : Theory) (F : OperatorField T) (V : T.L)
    (j N m : ℕ) (C : ℝ) : Prop :=
  ∀ k f v, ‖(T.U.energy k (F V f v) : T.H)‖ ≤
    2^(k+m) * C * operatorMass j (k+m) f * ‖(T.U.energy (k+(N+m)) v : T.H)‖

def PreciseClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ)
    (A : MatrixForm T) (F : OperatorField T),
    T.U.SpectrumIn forwardCone → Core T (Submodule.span ℂ (Set.range E)) →
    Matches E (traceKernel J) A → SharpBound A → PlaneField E A F →
    ∀ V j N m C, 0 ≤ C → GridOrder E J V j N m C → OperatorOrder T F V j N m C

def MassClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ),
    T.U.SpectrumIn forwardCone → Core T (Submodule.span ℂ (Set.range E)) →
    SpatialBound E J → SpatialStar J → SpatialMove E J →
    ∃! A : MatrixForm T, Matches E (traceKernel J) A ∧ SharpBound A ∧
      ∃! F : OperatorField T, PlaneField E A F ∧
        ∀ V, ∃ (j m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k f v,
          ‖(T.U.energy k (F V f v) : T.H)‖ ≤
            2^(k+m) * C * operatorMass j (k+m) f * ‖(T.U.energy (k+2*m) v : T.H)‖

#print axioms FieldReconstruction.sliceMass
#print axioms FieldReconstruction.operatorMass
#print axioms FieldReconstruction.SliceClaim
#print axioms FieldReconstruction.GridOrder
#print axioms FieldReconstruction.OperatorOrder
#print axioms FieldReconstruction.PreciseClaim
#print axioms FieldReconstruction.MassClaim
end FieldReconstruction
