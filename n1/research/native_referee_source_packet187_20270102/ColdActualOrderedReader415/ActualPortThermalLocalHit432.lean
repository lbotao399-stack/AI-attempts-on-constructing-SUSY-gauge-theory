import ActualPortThermalLocalTier432
/-! Original hitE weighted sum is over the true per-anchor Seal roster.
A common degree price pays each local coefficient without multiplying
by a volume factor. Actual full local coefficient bounds must be
supplied by the original coBooks, not by the scalar-only PlotQ. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Branch Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 650000
variable {n Y:Type*}[Fintype n][LinearOrder n][Fintype Y][DecidableEq Y]
theorem actualPortThermalLocalHit432(T:Seal Y→Dough n)(w:Seal Y→ℝ)
    (H a C:ℝ)(hH:1≤H)(hOwn:∀S,tier H (T S).val≤w S)
    (hHit:∀i,hitE a w i≤C)(i:Y):
    hitE a (fun S=>tier 1 (actualPortPastryResidual432 (T S)).val) i≤H⁻¹*C:=by
  have hH':0≤H⁻¹:=inv_nonneg.mpr (zero_le_one.trans hH)
  calc
    _≤hitE a (fun S=>H⁻¹*w S) i:=by
      unfold hitE
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        ((actualPortPastryResidualTier432 (T S) H hH).trans
          (mul_le_mul_of_nonneg_left (hOwn S) hH')) (rent_pos _ _).le
    _=H⁻¹*hitE a w i:=by unfold hitE; rw [mul_sum]; apply sum_congr rfl;intro S _;ring
    _≤_:=mul_le_mul_of_nonneg_left (hHit i) hH'
theorem actualPortThermalLocalHitScaled432(T:Seal Y→Dough n)(w:Seal Y→ℝ)
    (σ h a C:ℝ)(k:ℕ)(hσ:0<σ)(hσ1:σ≤1)(hh:1≤h)
    (hOwn:∀S,tier (h/σ^k) (T S).val≤w S)(hHit:∀i,hitE a w i≤C)(i:Y):
    hitE a (fun S=>tier 1 (actualPortPastryResidual432 (T S)).val) i≤σ^k/h*C:=by
  have hH:1≤h/σ^k:=(le_div_iff₀ (pow_pos hσ k)).mpr (by simpa using (pow_le_one₀ hσ.le hσ1).trans hh)
  exact (actualPortThermalLocalHit432 T w _ a C hH hOwn hHit i).trans_eq (by rw [inv_div])
end
end Paper
#print axioms Paper.actualPortThermalLocalHit432
#print axioms Paper.actualPortThermalLocalHitScaled432
