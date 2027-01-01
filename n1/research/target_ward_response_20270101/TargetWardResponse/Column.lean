import TargetWardResponse.Self

/-! Polynomial column locality at the very same radius as row locality. -/

namespace TargetWardResponse
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts
variable (cut : Paper.Lattice N) (V : GaugeField N)
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ)

theorem poly_column (x y : Component N) (d : far m y.1 e) :
    polySlope cut V e a m x y = 0 := by
  let entry := (Matrix.entryLinearMap ℝ ℂ x y).toContinuousLinearMap
  let A := fun t : ℝ => hermitianWilson cut (turnLink e a t V)
  have h := ((approximate_smooth m) (A 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hermitian_deriv cut V e a)
  have v := entry.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have f : (fun t => entry (approxP (A t) m)) =
      (fun _ => approxP (hermitianWilson cut V) m x y) := by
    funext t
    change approxP (hermitianWilson cut (turnLink e a t V)) m x y = _
    rw [poly_real cut _ m x y, local_poly cut V e a t m y x d, ← poly_real]
  have k : HasDerivAt (fun t => entry (approxP (A t) m)) (polySlope cut V e a m x y) 0 := by
    dsimp only [A] at v
    rw [turnLink_zero] at v
    exact v
  rw [f] at k
  exact k.unique (hasDerivAt_const _ _)

theorem column_zero (x y : Component N) (d : far m y.1 e) :
    approxSlope cut V e a m x y = 0 := by
  rw [approxSlope, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun p _ => by rw [poly_column cut V e a m p y d, mul_zero]

theorem either (h : Regular V) (x y : Component N)
    (d : far m x.1 e ∨ far m y.1 e ∨ 1 + m * 2 < separation x.1 y.1) :
    ‖overlapSlope cut V e a x y‖ ≤ amplitude * rate^m := by
  rcases d with d | d | d
  · exact decay cut V e a m h x y (.inl d)
  · have b := (norm_entry _ x y).trans (uniform cut V e a m h)
    rwa [Matrix.sub_apply, column_zero cut V e a m x y d, sub_zero] at b
  exact decay cut V e a m h x y (.inr d)

end
end TargetWardResponse

#print axioms TargetWardResponse.poly_column
#print axioms TargetWardResponse.column_zero
#print axioms TargetWardResponse.either
