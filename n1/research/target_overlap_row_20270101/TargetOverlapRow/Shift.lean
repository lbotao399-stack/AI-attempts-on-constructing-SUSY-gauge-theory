import TargetOverlapRow.Quarter
import TargetOverlapRow.Overlap

/-! A volume-independent bound on the directional hopping matrix without any regularity of the two rotations. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

theorem shift_chord (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Fin 4) :
    hoppingSlope cut V e a i =
    hopping cut (turnLink e a angle V) i - hopping cut (turnLink e a (-angle) V) i := by
  ext p q
  simp only [hoppingSlope, hopping, Matrix.sub_apply, Matrix.of_apply]
  by_cases h : (p.1,i) = e
  · simp only [turnLink, h, Function.update_self, adjoint_mul, chord, sub_mul]
    split <;> simp [mul_sub]
  · simp [turnLink, h]

theorem shift_miss (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Fin 4) (h : i ≠ e.2) :
    hoppingSlope cut V e a i = 0 := by
  ext p q
  have r : (p.1, i) ≠ e := fun f => h (congrArg Prod.snd f)
  simp [hoppingSlope, r]

theorem hop_unit (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) :
    ‖hopping cut V i‖ = 1 := by
  rw [← shift_is]
  exact (frame (N := N) adjointHom V cut).shift_norm i

theorem hop_bound (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Fin 4) :
    ‖hoppingSlope cut V e a i‖ ≤ 2 := by
  rw [shift_chord]
  exact (norm_sub_le _ _).trans (by rw [hop_unit, hop_unit]; norm_num)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.shift_chord
#print axioms TargetOverlapRow.shift_miss
#print axioms TargetOverlapRow.hop_unit
#print axioms TargetOverlapRow.hop_bound
