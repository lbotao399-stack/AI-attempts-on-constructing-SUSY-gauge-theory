import TargetWardResponse.TwoSided

/-! Absolute row sums of the spin matrices in the native forward variation. -/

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

theorem gamma_row (μ : Fin 4) : (∑ s, ‖gamma μ α s‖) = 1 := by
  fin_cases μ <;> fin_cases α <;> simp [Paper.gamma, Fin.sum_univ_succ]

theorem charge_row : (∑ s, ‖chargeConj α s‖) = 1 := by
  fin_cases α <;> simp [chargeConj, Fin.sum_univ_succ]

theorem product_row (A B : Matrix (Fin 4) (Fin 4) ℂ)
    (ha : ∑ s, ‖A α s‖ ≤ 1) (hb : ∀ r, ∑ s, ‖B r s‖ ≤ 1) :
    ∑ s, ‖(A*B) α s‖ ≤ 1 := by
  simp only [Matrix.mul_apply]
  refine (Finset.sum_le_sum fun s _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun r _ => ?_).trans ha
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb r)

theorem triple_row (θ η : Fin 4) :
    ∑ s, ‖(gamma θ * gamma η * chargeConj) α s‖ ≤ 1 :=
  product_row α _ _ (product_row α _ _ (gamma_row α θ).le
    (fun r => (gamma_row r η).le)) fun r => (charge_row r).le

end
end TargetWardResponse

#print axioms TargetWardResponse.gamma_row
#print axioms TargetWardResponse.charge_row
#print axioms TargetWardResponse.product_row
#print axioms TargetWardResponse.triple_row
