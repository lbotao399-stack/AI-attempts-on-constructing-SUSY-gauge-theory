import PuClaim
import ChVTarget
import LoReflectClaim
import DmState

/-!
# Scalar chiral moments in every extreme representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorValue ChiralValues SectorPurity
namespace PureMoments
variable {T : Theory}

def FactorClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ‖(T.Ω : T.H)‖ = 1 → Extreme T →
    ChargeLift.Data T → T.a ≠ 0 → EnergyBound T → Spin T →
    ∃ (η : T.L →ₗ[ℂ] ℂ) (B : T.U.BorelCalculus)
      (D : (E4 → ℂ) → Module.End ℂ T.U.smooth),
      Realizes B D ∧
      (∀ V (h : Test), ⟪(T.Ω : T.H),(T.field V h T.Ω : T.H)⟫_ℂ =
        (∫ x, h x) * η V) ∧
      (∀ a V, η (T.δ a V) = 0 ∧ η (T.δb a V) = 0) ∧
      ∀ {n : ℕ} (V : Fin n → T.L), (∀ i, Chiral T (V i)) →
        ∀ (w : T.H) (v : T.U.smooth), Fixed T w → Fixed T v →
          (∃ F, Reconstructs T D V w v F) ∧
          ∀ F, Reconstructs T D V w v F → ∀ x : Fin n → E4, Function.Injective x →
            F x = (∏ i, η (V i)) * ⟪w,(v : T.H)⟫_ℂ

def ReflectedClaim : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {ι : Type} {v : ι → T.H} {F : ι → ℝ → T.H},
    Seed T → Graded T → ChargeLift.Data T → LorentzGerm.Heat T K →
    Dense ((Submodule.span ℂ (Set.range v)) : Set T.H) →
    (∀ i, LorentzGerm.Recenter T K (v i) (F i 0) ∧ LorentzReflect.ReflectPatch T K (F i)) →
    ∀ (L : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c → Domination T L c →
      Ward T L ∧ ∃! u : T.U.smooth, Vector T L u ∧ Fixed T u ∧
        (∀ A : SL2, T.U.lor A u = u) ∧ ∀ a, T.Q a u = 0 ∧ T.Qb a u = 0

#print axioms PureMoments.FactorClaim
#print axioms PureMoments.ReflectedClaim
end PureMoments
