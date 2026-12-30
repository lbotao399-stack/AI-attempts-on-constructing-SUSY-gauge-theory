import SzClaim

/-!
# Identification by a single escaping family and the exact norm defect
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

def Detect : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ A ∈ localPoly T,
    ∀ {ι : Type} {F : Filter ι}, F.NeBot → ∀ X : ι → E4,
      Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
      ∀ Y : T.H →L[ℂ] T.H, LiftFor T E A Y ↔
        ∀ B ∈ localPoly T, ∀ B' ∈ localPoly T,
          Tendsto (fun i => ⟪(B' T.Ω : T.H),(shifted T A (X i) (B T.Ω) : T.H)⟫_ℂ) F
            (𝓝 ⟪(B' T.Ω : T.H),Y (B T.Ω : T.H)⟫_ℂ)

def Variance : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ A ∈ localPoly T, ∀ D ∈ localPoly T,
    (∀ v w : T.U.smooth, ⟪(w : T.H),(A v : T.H)⟫_ℂ = ⟪(D w : T.H),(v : T.H)⟫_ℂ) →
    ∀ Z Y : T.H →L[ℂ] T.H, LiftFor T E A Z → LiftFor T E (D*A) Y →
    ∀ {ι : Type} {F : Filter ι} {X : ι → E4},
      Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
      ∀ v : T.U.smooth, Tendsto (fun i => ‖(shifted T A (X i) v : T.H) - Z v‖ ^ 2) F
        (𝓝 ((⟪(v : T.H),Y v⟫_ℂ).re - ‖Z v‖ ^ 2))

def StrongCriterion : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ A ∈ localPoly T,
    ∀ Z : T.H →L[ℂ] T.H, LiftFor T E A Z →
    ∀ {ι : Type} {F : Filter ι}, F.NeBot → ∀ X : ι → E4,
      Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
      (Fixed T (A T.Ω) ↔
        ∀ v : T.U.smooth, Tendsto (fun i => (shifted T A (X i) v : T.H)) F (𝓝 (Z v)))

#print axioms SectorLimit.Detect
#print axioms SectorLimit.Variance
#print axioms SectorLimit.StrongCriterion
end SectorLimit
