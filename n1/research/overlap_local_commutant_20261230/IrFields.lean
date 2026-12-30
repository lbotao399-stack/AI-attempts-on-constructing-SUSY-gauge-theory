import IrClaim

/-!
# Commutation as forms on two local vectors, tested on one field at a time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def Single (T : Theory) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ V : T.L, ∀ f g : Test, HasCompactSupport f → (∀ x, g x = conj (f x)) →
    ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
    ⟪(w : T.H),B (T.field V f v : T.H)⟫_ℂ =
      ⟪(T.field (T.star V) g w : T.H),B (v : T.H)⟫_ℂ

def SingleClaim : Prop :=
  ∀ {T : Theory}, SYM T → ∀ B : T.H →L[ℂ] T.H,
    Single T B ↔ ∃ c : ℂ, B = c • (1 : T.H →L[ℂ] T.H)

def Invariance : Prop :=
  ∀ {T : Theory}, SYM T → ∀ B : T.H →L[ℂ] T.H, Commutes T B →
    ∀ x, T.U.trans x (B T.Ω) = B T.Ω

#print axioms LocalCommutant.Single
#print axioms LocalCommutant.SingleClaim
#print axioms LocalCommutant.Invariance
end LocalCommutant
