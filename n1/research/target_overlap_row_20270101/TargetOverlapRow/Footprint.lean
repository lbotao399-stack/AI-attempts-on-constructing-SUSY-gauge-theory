import TargetOverlapRow.Tangent

/-! The Wilson polynomial only reads edges whose two endpoints lie in the row neighborhood. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

def far (m : ℕ) (x : Paper.Lattice N) (e : Paper.Lattice N × Fin 4) : Prop :=
  1 + m * 2 < separation x e.1 ∨ 1 + m * 2 < separation x (e.1 + unitStep e.2)

theorem agree (V : GaugeField N) (e : Paper.Lattice N × Fin 4) (a : Fin 3) (t : ℝ)
    {m : ℕ} {x : Paper.Lattice N} (d : far m x e) :
    Agrees (within (N := N) x (1 + m * 2)) (turnLink e a t V) V := by
  intro u h h'
  have ne : u ≠ e := by
    rintro rfl
    exact d.elim (not_lt_of_ge h) (not_lt_of_ge h')
  exact Function.update_of_ne ne _ _

theorem local_poly (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (t : ℝ)
    (m : ℕ) (x y : Component N) (d : far m x.1 e) :
    approxP (hermitianWilson cut (turnLink e a t V)) m x y =
      approxP (hermitianWilson cut V) m x y := by
  rw [← hermitian_is, ← hermitian_is cut V]
  exact (approximateLocal (N := N) adjointHom cut m).localU x y _ _ (agree V e a t d)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.far
#print axioms TargetOverlapRow.agree
#print axioms TargetOverlapRow.local_poly
