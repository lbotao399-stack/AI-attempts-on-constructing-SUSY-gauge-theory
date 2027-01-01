import TargetWardResponse.Clifford

/-! The whole shifted spin and color row costs at most 24 times the absolute bare coupling. -/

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
variable (x : Paper.Lattice N) (α : Fin 4)

theorem plane (U : GaugeField (N*2)) (a : Fin 3) (θ η : Fin 4) :
    (∑ s, ‖fieldStrength U x θ η a * (gamma θ * gamma η * chargeConj) α s‖) ≤ 1 := by
  simp only [norm_mul, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (triple_row α θ η) (norm_nonneg _)).trans
    (by rw [mul_one]; exact strength_bound U _ _ _ _)

theorem one_color (β : ℝ) (U : GaugeField (N*2)) (a : Fin 3) :
    (∑ s, ‖gluinoShift β x α s a U‖) ≤ 8 * |β| := by
  let f := fun s θ η => fieldStrength U x θ η a * (gamma θ * gamma η * chargeConj) α s
  have e : (∑ s, ‖∑ θ, ∑ η, f s θ η‖) ≤ 16 := by
    refine (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun θ _ => norm_sum_le _ _)).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun θ _ => ?_ : (∑ θ, ∑ s, ∑ η, ‖f s θ η‖) ≤
      ∑ _θ : Fin 4, (4:ℝ)).trans (by norm_num)
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun η _ => plane x α U a θ η).trans (by norm_num)
  simp only [gluinoShift, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ |β|/2)).trans (le_of_eq (by ring))

theorem all_colors (β : ℝ) (U : GaugeField (N*2)) :
    (∑ s, ∑ a, ∑ u, ‖gluinoShift β x α s a U * chargeConj s u‖) ≤ 24 * |β| := by
  simp only [norm_mul, ← Finset.mul_sum, charge_row, mul_one]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => one_color x α β U a).trans ?_
  norm_num
  linarith

end
end TargetWardResponse

#print axioms TargetWardResponse.plane
#print axioms TargetWardResponse.one_color
#print axioms TargetWardResponse.all_colors
