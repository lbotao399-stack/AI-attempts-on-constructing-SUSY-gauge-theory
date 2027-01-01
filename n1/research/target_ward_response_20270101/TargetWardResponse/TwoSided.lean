import TargetWardResponse.Column

/-! An arbitrary combination of columns supported far from the link. Neither the size of the support nor the volume enters. -/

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

theorem column_error (h : Regular V) (v : Component N → ℂ)
    (d : ∀ y : Component N, v y ≠ 0 → far m y.1 e) :
    ∑ j, ‖∑ k, overlapSlope cut V e a j k * v k‖ ^ 2 ≤
      (amplitude * rate^m)^2 * ∑ k, ‖v k‖ ^ 2 := by
  let T := overlapSlope cut V e a - approxSlope cut V e a m
  have g : ∀ j k, overlapSlope cut V e a j k * v k = T j k * v k := by
    intro j k
    by_cases nz : v k = 0
    · simp [nz]
    simp only [T, Matrix.sub_apply, column_zero cut V e a m j k (d k nz), sub_zero]
  simp_rw [g]
  have f := Matrix.l2_opNorm_mulVec T (WithLp.toLp 2 v)
  rw [WithLp.ofLp_toLp] at f
  have t := pow_le_pow_left₀ (norm_nonneg _) f 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at t
  exact t.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (uniform cut V e a m h) 2) (by positivity))

end
end TargetWardResponse

#print axioms TargetWardResponse.column_error
