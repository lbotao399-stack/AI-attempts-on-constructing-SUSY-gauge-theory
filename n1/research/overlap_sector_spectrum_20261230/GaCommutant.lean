import GaClaim

/-!
# The weak tests on the old family and the conjugation action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

open InvariantClosure

def old (T : Theory) (M : Submodule ℂ T.L) : Submodule ℂ T.U.smooth :=
  Submodule.span ℂ {v | ∃ l, Allowed T M l ∧ v = word T l T.Ω}

def Tests (T : Theory) (M : Submodule ℂ T.L) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ V ∈ M, ∀ f g : Test, HasCompactSupport f → (∀ x, g x = conj (f x)) →
    ∀ v ∈ old T M, ∀ w ∈ old T M,
    ⟪(w : T.H),B (T.field V f v : T.H)⟫_ℂ =
      ⟪(T.field (T.star V) g w : T.H),B (v : T.H)⟫_ℂ

def act (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B : T.H →L[ℂ] T.H) : T.H →L[ℂ] T.H :=
  G.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp G.symm.toContinuousLinearEquiv.toContinuousLinearMap)

def FewerClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L}, Seed T → Graded T → Stable T M → Total T M →
    ∀ B, Tests T M B ↔ Single T B

def NormalClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Graded T → Stable T M → Total T M → Fourth T M γ →
    ∀ G, Implements T M γ G → ∀ B,
      (Single T (act T G B) ↔ Single T B) ∧
      (Corner T (act T G B) ↔ Corner T B) ∧
      (∀ E, Projection T E → (WOT T E (act T G B) ↔ WOT T E B)) ∧
      (∀ z, Lifts T z B → Lifts T (act T G z) (act T G B)) ∧
      ⟪(T.Ω : T.H),act T G B T.Ω⟫_ℂ = ⟪(T.Ω : T.H),B T.Ω⟫_ℂ

#print axioms SectorSymmetry.old
#print axioms SectorSymmetry.Tests
#print axioms SectorSymmetry.act
#print axioms SectorSymmetry.FewerClaim
#print axioms SectorSymmetry.NormalClaim
end SectorSymmetry
