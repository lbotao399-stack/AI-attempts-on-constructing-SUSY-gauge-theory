import IrFields
import CoreClaim

/-!
# Weak forms and strong commutation without a unique vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

structure Seed (T : Theory) : Prop where
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  total : LocalCore.Total T.U T.localVectors

def Fixed (T : Theory) (v : T.H) : Prop := ∀ x, T.U.trans x v = v

def Strong (T : Theory) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ v : T.U.smooth, ∃ w : T.U.smooth, (w : T.H) = B (v : T.H) ∧
    ∀ A ∈ localPoly T, B (A v : T.H) = (A w : T.H)

def Action (T : Theory) (B : T.H →L[ℂ] T.H) : Prop :=
  ∃ b : T.U.smooth, Fixed T b ∧ ∀ A ∈ localPoly T, B (A T.Ω : T.H) = (A b : T.H)

def Identification : Prop :=
  ∀ {T : Theory}, Seed T → ∀ B : T.H →L[ℂ] T.H,
    (Single T B ↔ Commutes T B) ∧ (Single T B ↔ Action T B) ∧
    (Single T B ↔ Strong T B) ∧
    (Single T B → ∀ x v, B (T.U.trans x v) = T.U.trans x (B v))

def Separating : Prop :=
  ∀ {T : Theory}, Seed T → ∀ B C : T.H →L[ℂ] T.H, Single T B → Single T C →
    B T.Ω = C T.Ω → B = C

#print axioms MixedVacuum.Seed
#print axioms MixedVacuum.Fixed
#print axioms MixedVacuum.Strong
#print axioms MixedVacuum.Action
#print axioms MixedVacuum.Identification
#print axioms MixedVacuum.Separating
end MixedVacuum
