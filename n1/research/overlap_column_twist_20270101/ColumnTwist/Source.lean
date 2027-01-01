import ColumnTwist.Bijective
import WeightTurn.Lift

/-! One lift works simultaneously on all filtered label spaces. The output keeps all six top doubled weights. It need not represent the same class after the lower pieces are added. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace ColumnTwist

variable {C : Factor → Factor → ℂ}
  {J : Label →ₗ[ℂ] Raw}

def field (C : Factor → Factor → ℂ) (J : Label →ₗ[ℂ] Raw) : Label →ₗ[ℂ] Raw :=
  (start C false).comp J

theorem label_turn (k : Balanced C) (s : WeightTurn.Lift J) (V : Label) :
    field C J (lQuarter V) = rawQuarter (field C J V) := by
  rw [field,LinearMap.comp_apply,LinearMap.comp_apply,s.phase,intertwine k]

theorem label_gauge (h : Parity C) (e : Invariant C) (s : WeightTurn.Lift J)
    {d : ℕ} {V : Label} (v : V ∈ Label.dim d) :
    field C J V ∈ polyDim d := gauge h e (s.filtered d V v)

theorem label_upper (C : Factor → Factor → ℂ) (s : WeightTurn.Lift J)
    {d m : ℕ} {V : Label} (v : V ∈ Label.dim d) (e : d < m+6) :
    WeightTurn.piece m (field C J V) = J (WeightTurn.part m V) :=
  (top C (s.filtered d V v).1 e).trans (s.split m V)

theorem label_faithful (h : Parity C) (s : WeightTurn.Lift J) :
    Injective (field C J) := by
  intro V W e
  obtain ⟨d,v⟩ := OneMap.exists_dim V
  obtain ⟨j,w⟩ := OneMap.exists_dim W
  exact s.faithful (faithful h (s.filtered d V v).1 (s.filtered j W w).1 e)

end ColumnTwist

#print axioms ColumnTwist.label_turn
#print axioms ColumnTwist.label_gauge
#print axioms ColumnTwist.label_upper
#print axioms ColumnTwist.label_faithful
