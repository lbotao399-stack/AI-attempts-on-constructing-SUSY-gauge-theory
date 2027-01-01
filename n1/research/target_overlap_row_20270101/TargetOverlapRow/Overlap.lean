import TargetOverlapRow.Support

/-! The geometric error bound in operator norm and on individual matrix entries. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

theorem chir (cut : Paper.Lattice N) (V : GaugeField N) :
    ‖(onSpin gammaFive : FieldOp N)‖ = 1 := by
  have h := (frame (N := N) adjointHom V cut).chir_norm
  change ‖spin N (Fin 3) grading‖ = 1 at h
  rw [spin_is] at h
  exact h

def approxSlope (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) : FieldOp N :=
  onSpin gammaFive * polySlope cut V e a m

theorem approx_zero (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3)
    (m : ℕ) (x y : Component N) (d : excluded m e x y) :
    approxSlope cut V e a m x y = 0 := by
  rw [approxSlope, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : x.1 = l.1
  · rw [stops cut V e a m l y (by unfold excluded at *; rw [← h]; exact d), mul_zero]
  simp [onSpin, h]

theorem approximation (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) (h : Regular V) :
    ‖overlapSlope cut V e a - approxSlope cut V e a m‖ ≤
      139264 * ‖hermitianSlope cut V e a‖ * rate^m := by
  have s := band (N := N) adjointHom V cut (plaq_regular V h)
  rw [hermitian_is] at s
  rw [approxSlope, overlapSlope, ← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [chir cut V, one_mul]
  exact remainder s _ _

theorem entry (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) (h : Regular V)
    (x y : Component N) (d : excluded m e x y) :
    ‖overlapSlope cut V e a x y‖ ≤ 139264 * ‖hermitianSlope cut V e a‖ * rate^m := by
  have r := (norm_entry _ x y).trans (approximation cut V e a m h)
  rwa [Matrix.sub_apply, approx_zero cut V e a m x y d, sub_zero] at r

end
end TargetOverlapRow

#print axioms TargetOverlapRow.chir
#print axioms TargetOverlapRow.approxSlope
#print axioms TargetOverlapRow.approx_zero
#print axioms TargetOverlapRow.approximation
#print axioms TargetOverlapRow.entry
