import ChVFibers

/-!
# Inputs and existence for Euclidean chiral moments without prior sector decomposition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

def SpinClaim : Prop :=
  ∀ {T : Theory}, (∀ a (v : T.U.smooth), T.U.lor (-1) (T.Q a v) =
    ∑ b, ((-1 : SL2)⁻¹).1 a b •
      (T.Q b ⟨T.U.lor (-1) v,PoincareRep.lor_mem v.2 (-1)⟩ : T.H)) → Spin T

def Target : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ChargeLift.Data T → T.a ≠ 0 →
    EnergyBound T → Spin T →
    ∃ (E : T.H → T.U.smooth) (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H))
      (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth),
      Projection T E ∧ Values T E z ∧ Realizes B D ∧
      (∀ l : List (T.L × Test), (∀ p ∈ l, Chiral T p.1) → Factors T E z l) ∧
      ∀ {n : ℕ} (V : Fin n → T.L), (∀ i, Chiral T (V i)) →
        (∀ (x : Fin n → E4) (h : Fin n → Test), (∀ i, ∫ y, h i y = 1) →
          ∀ v : T.H, (E (ordered T D V x h (E v)) : T.H) = moment T z V (E v)) ∧
        ∀ (w : T.H) (v : T.U.smooth), Fixed T w → Fixed T v →
          (∃ F, Reconstructs T D V w v F) ∧
          ∀ F, Reconstructs T D V w v F → ∀ x : Fin n → E4, Function.Injective x →
            F x = ⟪w,moment T z V (v : T.H)⟫_ℂ

#print axioms ChiralValues.SpinClaim
#print axioms ChiralValues.Target
end ChiralValues
