import MixLocal

/-!
# The bounded weak commutant on the compact local core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing

def Commutes (T : Theory) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ A ∈ localPoly T, ∀ D : Module.End ℂ T.U.smooth, (∀ u z : T.U.smooth,
      ⟪(z : T.H),(A u : T.H)⟫_ℂ = ⟪(D z : T.H),(u : T.H)⟫_ℂ) →
    ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
    ⟪(w : T.H),B (A v : T.H)⟫_ℂ = ⟪(D w : T.H),B (v : T.H)⟫_ℂ

def Claim : Prop :=
  ∀ {T : Theory}, SYM T → ∀ B : T.H →L[ℂ] T.H, Commutes T B →
    ∃ c : ℂ, B = c • (1 : T.H →L[ℂ] T.H)

def Opposite : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → ∀ a b c d : H,
    (∀ x, ⟪a,U.trans x b⟫_ℂ = ⟪c,U.trans (-x) d⟫_ℂ) →
    ∀ x, ⟪a,U.trans x b⟫_ℂ = ⟪a,b⟫_ℂ

#print axioms LocalCommutant.Commutes
#print axioms LocalCommutant.Claim
#print axioms LocalCommutant.Opposite
end LocalCommutant
