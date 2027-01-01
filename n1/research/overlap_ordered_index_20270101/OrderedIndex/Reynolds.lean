import OrderedIndex.Smear
import OrderedIndex.Conjugate

/-! A projection of renormalization maps, with no transfer of physical estimates between different maps. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
namespace OrderedIndex

variable {tr : Trajectory}

/-- The arithmetic mean over the four conjugates. -/
def projectMap (R : Renormalization tr) : Renormalization tr :=
  midpoint (midpoint R (conjugate (conjugate R)))
    (midpoint (conjugate R) (conjugate (conjugate (conjugate R))))

theorem ren_ext {R S : Renormalization tr}
    (h : ∀ i N V γ, R.ren i N V γ = S.ren i N V γ) : R = S := by
  have e : R.ren = S.ren := by
    funext i N
    ext V γ
    exact h _ _ _ _
  cases R
  cases S
  cases e
  rfl

theorem midpoint_self (R : Renormalization tr) : midpoint R R = R := by
  apply ren_ext
  intro i N V γ
  rw [midpoint_ren, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_smul]

theorem aligned_project (R : Renormalization tr) : Aligned (projectMap R) := by
  intro i N V γ
  simp only [projectMap, midpoint_ren, conjugate_ren, map_smul, map_add, rawQuarter_four,
    lQuarter_four]
  module

theorem conjugate_fixed {R : Renormalization tr} (h : Aligned R) : conjugate R = R := by
  apply ren_ext
  intro i N V γ
  rw [conjugate_ren, h, lQuarter_four]

theorem retraction (R : Renormalization tr) : projectMap R = R ↔ Aligned R := by
  constructor
  · intro e
    exact e ▸ aligned_project R
  · intro h
    simp only [projectMap, conjugate_fixed h, midpoint_self]

theorem twice_project (R : Renormalization tr) : projectMap (projectMap R) = projectMap R :=
  (retraction _).mpr (aligned_project R)

end OrderedIndex

#print axioms OrderedIndex.ren_ext
#print axioms OrderedIndex.midpoint_self
#print axioms OrderedIndex.aligned_project
#print axioms OrderedIndex.conjugate_fixed
#print axioms OrderedIndex.retraction
#print axioms OrderedIndex.twice_project
