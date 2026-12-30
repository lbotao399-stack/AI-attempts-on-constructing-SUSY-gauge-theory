import GoT.Defs

/-!
# Vacuum clustering along arbitrary escaping spacetime translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Unique (U : PoincareRep H) (Ω : H) : Prop :=
  ∀ v, (∀ x, U.trans x v = v) → v ∈ Submodule.span ℂ {Ω}

def Mixing (U : PoincareRep H) (Ω : H) : Prop :=
  ∀ {ι : Type} {F : Filter ι} {X : ι → E4}, Tendsto (fun i => ‖X i‖) F atTop →
    ∀ v w : H, Tendsto (fun i => ⟪w,U.trans (X i) v⟫_ℂ) F (𝓝 (⟪w,Ω⟫_ℂ * ⟪Ω,v⟫_ℂ))

def Criterion : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (Ω : H), ‖Ω‖ = 1 → (∀ x, U.trans x Ω = Ω) →
    (Unique U Ω ↔ Mixing U Ω)

#print axioms SpacetimeMixing.Unique
#print axioms SpacetimeMixing.Mixing
#print axioms SpacetimeMixing.Criterion
end SpacetimeMixing
