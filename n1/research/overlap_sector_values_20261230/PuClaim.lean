import DmClaim
import MixClaim

/-!
# Purity, clustering and the invariant subspace of the mixed representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

def Positive (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) : Prop :=
  ∀ A D : localPoly T, (∀ v w : T.U.smooth,
    ⟪(w : T.H),(A.val v : T.H)⟫_ℂ = ⟪(D.val w : T.H),(v : T.H)⟫_ℂ) →
    ∀ X : localPoly T, X.val = D.val * A.val → (F X).im = 0 ∧ 0 ≤ (F X).re

def State (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) : Prop :=
  Positive T F ∧ ∀ I : localPoly T, I.val = 1 → F I = 1

def Extreme (T : Theory) : Prop :=
  ∀ F G : localPoly T →ₗ[ℂ] ℂ, State T F → State T G → ∀ t : ℝ, 0 < t → t < 1 →
    (∀ A : localPoly T, ⟪(T.Ω : T.H),(A.val T.Ω : T.H)⟫_ℂ =
      (t : ℂ) * F A + (1 - (t : ℂ)) * G A) → F = G

def Parts (T : Theory) : Prop :=
  ∀ (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c → Domination T F c →
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ c ∧ ∀ A : localPoly T,
      F A = (r : ℂ) * ⟪(T.Ω : T.H),(A.val T.Ω : T.H)⟫_ℂ

def Scalar (T : Theory) : Prop :=
  ∀ B : T.H →L[ℂ] T.H, Single T B → ∃ r : ℂ, B = r • (1 : T.H →L[ℂ] T.H)

def Cluster (T : Theory) : Prop :=
  ∀ A ∈ localPoly T, ∀ {ι : Type} {F : Filter ι} {X : ι → E4},
    Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
    ∀ (v : T.U.smooth) (w : T.H),
      Tendsto (fun i => ⟪w,(shifted T A (X i) v : T.H)⟫_ℂ) F
        (𝓝 (⟪(T.Ω : T.H),(A T.Ω : T.H)⟫_ℂ * ⟪w,(v : T.H)⟫_ℂ))

def PurityClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ‖(T.Ω : T.H)‖ = 1 →
    (Extreme T ↔ Parts T) ∧ (Parts T ↔ Scalar T) ∧
    (Scalar T ↔ SpacetimeMixing.Unique T.U (T.Ω : T.H)) ∧
    (SpacetimeMixing.Unique T.U (T.Ω : T.H) ↔ Mixing T.U (T.Ω : T.H)) ∧
    (Mixing T.U (T.Ω : T.H) ↔ Cluster T)

def ConvexClaim : Prop :=
  ∀ {T : Theory}, ‖(T.Ω : T.H)‖ = 1 → (Extreme T ↔ Parts T)

def IrreducibleClaim : Prop :=
  ∀ {T : Theory}, Seed T → ‖(T.Ω : T.H)‖ = 1 →
    (Extreme T ↔ Scalar T) ∧ (SpacetimeMixing.Unique T.U (T.Ω : T.H) → Scalar T)

#print axioms SectorPurity.Positive
#print axioms SectorPurity.State
#print axioms SectorPurity.Extreme
#print axioms SectorPurity.Parts
#print axioms SectorPurity.Scalar
#print axioms SectorPurity.Cluster
#print axioms SectorPurity.PurityClaim
#print axioms SectorPurity.ConvexClaim
#print axioms SectorPurity.IrreducibleClaim
end SectorPurity
