import WeightTurn.Block

/-! The type of a differentiated and coloured factor is determined before applying a matrix to its spin argument. A curvature is even. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

def kind (p : Factor) : Option Bool :=
  match p.1 with
  | .curv .. => none
  | .gluino _ i => some (decide (i.val < 2))

def value : Option Bool → ℂ
  | none => 1
  | some true => Complex.I
  | some false => -Complex.I

theorem typed (p : Factor) : factorPhase p = value (kind p) := by
  obtain ⟨_ | ⟨ds,a⟩, b⟩ := p
  · rfl
  · by_cases h : a.val < 2 <;> simp [factorPhase,letterPhase,spinPhase,kind,value,h]

def crossing (l : List Factor) (j : Fin l.length) : ℂ :=
  if (kind l[j]).isSome then
    (-1) ^ (((l.take j.val).filter fun p => (kind p).isSome).length)
  else 1

def Balanced (C : Factor → Factor → ℂ) : Prop :=
  ∀ p q, C p q ≠ 0 → factorPhase p * factorPhase q = 1

theorem kind_bound (C : Factor → Factor → ℂ)
    (h : ∀ p q, C p q ≠ 0 → kind q = (kind p).map Bool.not) : Balanced C := by
  intro p q e
  rw [typed,typed,h p q e]
  cases kind p with
  | none => exact one_mul _
  | some b => cases b <;> simp [value,Complex.I_mul_I]

theorem factor_min (p : Factor) : 3 ≤ p.1.weight := by
  obtain ⟨_ | ⟨ds,a⟩, b⟩ := p <;> simp [Letter.weight]
  omega

end ColumnTwist

#print axioms ColumnTwist.typed
#print axioms ColumnTwist.kind_bound
#print axioms ColumnTwist.factor_min
