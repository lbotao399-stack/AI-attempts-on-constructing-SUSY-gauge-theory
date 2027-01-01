import TargetOverlapRow.Hermitian

/-! Fixed constants for every lattice size, seam and regular background. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

def amplitude : ℝ := 557056

theorem amp_pos : 0 < amplitude := by norm_num [amplitude]

theorem uniform (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) (h : Regular V) :
    ‖overlapSlope cut V e a - approxSlope cut V e a m‖ ≤ amplitude * rate^m := by
  refine (approximation cut V e a m h).trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg rate_pos.le m))
  unfold amplitude
  linarith [hermitian_bound cut V e a]

theorem at_zero (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) :
    approxSlope cut V e a 0 = 0 := by
  have f : (fun T : FieldOp N => approxP T 0) = (fun _ => (1/2:ℝ) • (1:FieldOp N)) := by
    funext T
    simp [approxP, rsApprox]
  rw [approxSlope, polySlope, f]
  simp

theorem bounded (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (h : Regular V) :
    ‖overlapSlope cut V e a‖ ≤ amplitude := by
  simpa only [at_zero, sub_zero, pow_zero, mul_one] using uniform cut V e a 0 h

theorem decay (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) (h : Regular V)
    (x y : Component N) (d : excluded m e x y) :
    ‖overlapSlope cut V e a x y‖ ≤ amplitude * rate^m := by
  have r := (norm_entry _ x y).trans (uniform cut V e a m h)
  rwa [Matrix.sub_apply, approx_zero cut V e a m x y d, sub_zero] at r

end
end TargetOverlapRow

#print axioms TargetOverlapRow.amplitude
#print axioms TargetOverlapRow.amp_pos
#print axioms TargetOverlapRow.uniform
#print axioms TargetOverlapRow.at_zero
#print axioms TargetOverlapRow.bounded
#print axioms TargetOverlapRow.decay
