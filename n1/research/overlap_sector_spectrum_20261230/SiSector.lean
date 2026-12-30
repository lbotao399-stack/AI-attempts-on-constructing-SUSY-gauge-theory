import GaSource
import GsClaim
import PuClaim

/-!
# An intrinsic distinction between two pure representations of a single field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

def PureValue (T : Theory) (c : ℂ) : Prop :=
  Seed T ∧ Graded T ∧ ‖(T.Ω : T.H)‖ = 1 ∧ SpacetimeMixing.Unique T.U T.Ω ∧
  ∀ f : Test, HasCompactSupport f → (∫ x, f x) = 1 →
    ⟪(T.Ω : T.H),(T.field T.φ f T.Ω : T.H)⟫_ℂ = c

def WeakMap (T Y : Theory) (B : T.H →L[ℂ] Y.H) : Prop :=
  ∀ f g : Test, HasCompactSupport f → (∀ x, g x = conj (f x)) →
    ∀ v ∈ T.localVectors, ∀ w ∈ Y.localVectors,
    ⟪(w : Y.H),B (T.field T.φ f v : T.H)⟫_ℂ =
      ⟪(Y.field (Y.star Y.φ) g w : Y.H),B (v : T.H)⟫_ℂ

def DisjointFields (T Y : Theory) : Prop :=
  ∀ B : T.H →L[ℂ] Y.H, WeakMap T Y B → B = 0

def DistinctClaim : Prop :=
  ∀ {T Y : Theory} {c d : ℂ}, PureValue T c → PureValue Y d → c ≠ d →
    DisjointFields T Y ∧ DisjointFields Y T ∧
    ¬ ∃ U : T.H ≃ₗᵢ[ℂ] Y.H, ∀ v : T.U.smooth,
      ∃ w : Y.U.smooth, (w : Y.H) = U (v : T.H) ∧
      ∀ f : Test, HasCompactSupport f → U (T.field T.φ f v) = (Y.field Y.φ f w : Y.H)

#print axioms SectorSign.PureValue
#print axioms SectorSign.WeakMap
#print axioms SectorSign.DisjointFields
#print axioms SectorSign.DistinctClaim
end SectorSign
