import LatticeDag.XiSymmetry

/-! Centering removes the entire one-slot test at each cutoff. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {P : Programme}

theorem short (i N : ℕ) (w : Word Label) (h : w.length = 1) :
    corrA P.R i N w = 0 := by
  obtain ⟨⟨V,f⟩,rfl⟩ := List.length_eq_one_iff.mp h
  exact corrA_single (P := P) i N V f

theorem one_slot (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test)
    (h : k = 1) : P.R.corr i N V f = 0 := by
  rw [←corrA_ofFn]
  apply short (P := P)
  simpa using h

end LatticeCharacter

#print axioms LatticeCharacter.short
#print axioms LatticeCharacter.one_slot
