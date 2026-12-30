import AmClaim

/-!
# Graded locality and the mixed commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

structure Graded (T : Theory) : Prop where
  rotate : ∀ (V : T.L) (f : Test) (v : T.U.smooth),
    T.U.lor (-1) (T.field V f v) =
      (T.field (T.par V) f ⟨T.U.lor (-1) v, PoincareRep.lor_mem v.2 (-1)⟩ : T.H)
  local_even : ∀ V W, T.par V = V → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = T.field W g * T.field V f
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)

def Abelian : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ B C : T.H →L[ℂ] T.H, Single T B → Single T C → B.comp C = C.comp B

def ConditionalMixing : Prop :=
  ∀ (T : Theory) (v : T.H), ∃ z : T.U.smooth, Fixed T z ∧
    (∀ u, Fixed T u → ⟪u,(z : T.H)⟫_ℂ = ⟪u,v⟫_ℂ) ∧
    ∀ {ι : Type} {F : Filter ι} {X : ι → E4}, Tendsto (fun i => ‖X i‖) F atTop →
      ∀ w : T.H, Tendsto (fun i => ⟪w,T.U.trans (X i) v⟫_ℂ) F (𝓝 ⟪w,(z : T.H)⟫_ℂ)

#print axioms MixedVacuum.Graded
#print axioms MixedVacuum.Abelian
#print axioms MixedVacuum.ConditionalMixing
end MixedVacuum
