import DmClaim
import QlDomain
import LoClaim
import SzClaim

/-!
# A common invariant vector, vacuum Ward identities and spacelike limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

def Vector (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) (u : T.U.smooth) : Prop :=
  ∀ A : localPoly T, F A = ⟪(u : T.H),(A.val T.Ω : T.H)⟫_ℂ

def Insertion (T : Theory) (u : T.U.smooth) (E : T.H → T.U.smooth) : Prop :=
  ∀ A ∈ localPoly T, ∀ P ∈ localPoly T,
    ∀ {ι : Type} {G : Filter ι} {X : ι → E4},
      Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) G atTop →
      Tendsto (fun i => ⟪(u : T.H),(shifted T A (X i) (P T.Ω) : T.H)⟫_ℂ) G
        (𝓝 ⟪(u : T.H),(P (E (A T.Ω)) : T.H)⟫_ℂ)

def Ward (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) : Prop :=
  ∀ a, ∀ P : localPoly T,
    (∃ D : localPoly T, ∀ v : T.U.smooth, Fixed T v → T.Q a (P.val v) = D.val v) ∧
    (∃ D : localPoly T, ∀ v : T.U.smooth, Fixed T v → T.Qb a (P.val v) = D.val v) ∧
    ∀ D : localPoly T, (T.Q a (P.val T.Ω) = D.val T.Ω ∨ T.Qb a (P.val T.Ω) = D.val T.Ω) →
      F D = 0

def StateLaw : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ E, Projection T E →
    ∀ (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c → Domination T F c →
    ∃! u : T.U.smooth, Vector T F u ∧ Fixed T u ∧ ‖(u : T.H)‖ ≤ c * ‖(T.Ω : T.H)‖ ∧
      Insertion T u E ∧
      (∀ {ι : Type} {W : ι → ℝ → T.H}, LorentzCorner.Euclidean T E W →
        ∀ L : SL2, T.U.lor L u = u) ∧
      (ChargeLift.Data T → Ward T F ∧ ∀ a, T.Q a u = 0 ∧ T.Qb a u = 0)

#print axioms DominatedState.Vector
#print axioms DominatedState.Insertion
#print axioms DominatedState.Ward
#print axioms DominatedState.StateLaw
end DominatedState
