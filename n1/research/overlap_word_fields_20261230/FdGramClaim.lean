import FdClaim

/-!
# Contractions of word matrix elements through finite Gram systems
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

def Normal {I : Type} (K : I → I → ℂ) (a : I → ℂ) (s : Finset I) (c : s → ℂ) : Prop :=
  ∀ i : s, ∑ j : s, c j * K i j = a i

def Contract {I : Type} (K : I → I → ℂ) (a b : I → ℂ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ s : Finset I, ∃ t : Finset I, s ⊆ t ∧
    ∃ c : t → ℂ, Normal K a t c ∧ ‖(∑ i : t, c i * b i) - z‖ < ε

def GramClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type} (E : I → H), Dense (Submodule.span ℂ (Set.range E) : Set H) →
    ∀ (v w : H) (z : ℂ), Contract (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ)
      (fun i => ⟪w,E i⟫_ℂ) z ↔ z = ⟪w,v⟫_ℂ

def GramLimitClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type} (E : I → H), Dense (Submodule.span ℂ (Set.range E) : Set H) →
    ∀ v w : H, ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      (∃ c, Normal (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ) t c) ∧
      ∀ c, Normal (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ) t c →
        ‖(∑ i : t, c i * ⟪w,E i⟫_ℂ) - ⟪w,v⟫_ℂ‖ < ε

#print axioms FieldReconstruction.Normal
#print axioms FieldReconstruction.Contract
#print axioms FieldReconstruction.GramClaim
#print axioms FieldReconstruction.GramLimitClaim
end FieldReconstruction
