import LatticeCharacter.Seeds
import LatticeDag.Split.Fields.Glue1

/-! A single family of separated words on projected generators. The selectors, means and observable order are part of the test. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {k : ℕ} {G : Set Label} {V : Fin k → Label} {z : Fin k → ℂ}

/-- Independently project one generator per slot. -/
def Pure (G : Set Label) (z : Fin k → ℂ) (V : Fin k → Label) : Prop :=
  ∀ j, Root (z j) ∧ ∃ W ∈ G, V j = project (z j) W

theorem Pure.eigenvalues (h : Pure G z V) : ∀ j, lQuarter (V j) = z j • V j := by
  intro j
  obtain ⟨r,W,_,e⟩ := h j
  rw [e,eigen r]

theorem pure_seeds (h : ∀ j, V j ∈ seeds G) : ∃ z, Pure G z V := by
  classical
  have e : ∀ j, ∃ z : ℂ, Root z ∧ ∃ W ∈ G, V j = project z W := by
    intro j
    obtain ⟨a,W,r,b,c⟩ := h j
    exact ⟨a,r,W,b,c⟩
  exact ⟨fun j => (e j).choose,fun j => (e j).choose_spec⟩

def ChargeTwo (P : Programme) (G : Set Label) (F : ℕ → ℕ → Word Label → ℂ) : Prop :=
  ∀ (s : Selection P.R) (k : ℕ), 2 ≤ k → ∀ (V : Fin k → Label) (f : Fin k → Test)
    (z : Fin k → ℂ), Sp f → Pure G z V → (∏ j, z j) = -1 →
    Tiny fun i N => F (s.p i) (s.c N) (List.ofFn fun j => (V j,f j))

end LatticeCharacter

#print axioms LatticeCharacter.Pure.eigenvalues
#print axioms LatticeCharacter.pure_seeds
