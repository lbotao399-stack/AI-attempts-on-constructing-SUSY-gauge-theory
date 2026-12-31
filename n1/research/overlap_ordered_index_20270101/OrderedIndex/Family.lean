import OrderedIndex.Reynolds
import LatticeCharacter.Reflection
import LatticeCharacter.Parity
import LatticeDag.OneMap

/-! Lift the actual rotation to derivative families. Its square is the original fermion parity, including all lattice indices. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

def familyQuarter : Fam →ₗ[ℂ] Fam where
  toFun F i N := Finsupp.mapRange.linearMap rawQuarter.toLinearMap (F i N)
  map_add' F G := by funext i N; exact map_add _ _ _
  map_smul' c F := by funext i N; ext γ; exact map_smul rawQuarter c (F i N γ)

theorem family_at (F : Fam) (i N : ℕ) (γ : List (Fin 4)) :
    familyQuarter F i N γ = rawQuarter (F i N γ) := rfl

theorem family_square (F : Fam) : familyQuarter (familyQuarter F) = fpar F := by
  funext i N
  ext γ
  exact raw_square _

theorem family_reflect (μ : Fin 4) (F : Fam) :
    familyQuarter (frefl μ F) = frefl μ (familyQuarter F) := by
  funext i N
  ext γ
  change rawQuarter (sign μ γ • refl μ (F i N γ)) = sign μ γ • refl μ (rawQuarter (F i N γ))
  rw [map_smul, raw_reflection]

theorem aligned_iff {tr : Trajectory} (R : Renormalization tr) :
    Aligned R ↔ ∀ V, fam R (lQuarter V) = familyQuarter (fam R V) := by
  constructor
  · intro a V
    funext i N
    ext γ
    exact (a i N V γ).symm
  · intro a i N V γ
    exact congrArg (fun F : Fam => F i N γ) (a V).symm

theorem aligned_parity {tr : Trajectory} {R : Renormalization tr} (h : Aligned R) (V : Label) :
    fam R (lpar V) = fpar (fam R V) := by
  have a := (aligned_iff _).mp h
  rw [← LatticeCharacter.square, a, a, family_square]

end OrderedIndex

#print axioms OrderedIndex.family_at
#print axioms OrderedIndex.family_square
#print axioms OrderedIndex.family_reflect
#print axioms OrderedIndex.aligned_iff
#print axioms OrderedIndex.aligned_parity
