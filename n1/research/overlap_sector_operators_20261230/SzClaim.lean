import VcStatements

/-!
# The lifted limit of widely separated mixed-vacuum polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

def LiftFor (T : Theory) (E : T.H → T.U.smooth) (A : Module.End ℂ T.U.smooth)
    (Z : T.H →L[ℂ] T.H) : Prop :=
  ∃ z : T.H →L[ℂ] T.H, Corner T z ∧
    (∀ v : T.H, z v = (E (A (E v)) : T.H)) ∧ Lifts T z Z ∧ ‖Z‖ = ‖z‖

def OrbitBound : Prop :=
  ∀ {T : Theory} (A D : Module.End ℂ T.U.smooth),
    (∀ v w : T.U.smooth, ⟪(w : T.H),(A v : T.H)⟫_ℂ = ⟪(D w : T.H),(v : T.H)⟫_ℂ) →
    ∀ v : T.U.smooth, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, ‖(shifted T A x v : T.H)‖ ≤ C

def SpacelikeLimit : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ A ∈ localPoly T,
    ∃! Z : T.H →L[ℂ] T.H, LiftFor T E A Z ∧
      ∀ {ι : Type} {F : Filter ι} {X : ι → E4},
        Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
        ∀ (v : T.U.smooth) (w : T.H),
          Tendsto (fun i => ⟪w,(shifted T A (X i) v : T.H)⟫_ℂ) F (𝓝 ⟪w,Z (v : T.H)⟫_ℂ)

def SpatialLimit : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ A ∈ localPoly T,
    ∀ Z : T.H →L[ℂ] T.H, LiftFor T E A Z →
    ∀ {ι : Type} {F : Filter ι} {X : ι → E4}, (∀ i, X i 0 = 0) →
      Tendsto (fun i => √(spaceSq (X i))) F atTop →
      ∀ B ∈ localPoly T, ∀ B' ∈ localPoly T,
        Tendsto (fun i => ⟪(B' T.Ω : T.H),(shifted T A (X i) (B T.Ω) : T.H)⟫_ℂ) F
          (𝓝 ⟪(B' T.Ω : T.H),Z (B T.Ω : T.H)⟫_ℂ)

#print axioms SectorLimit.LiftFor
#print axioms SectorLimit.OrbitBound
#print axioms SectorLimit.SpacelikeLimit
#print axioms SectorLimit.SpatialLimit
end SectorLimit
