import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Exact positive residual replacement of the original physical centered
effective inverse. No inverse of a massless selected mode is used. -/
theorem actualResidualKMinusMassCore (U:Config n)(m:ℝ)(hm:0 < m)
    (hM:IsUnit (massive U m).det):
    ((1-overlap U)*(massive U m)⁻¹)-((m:ℂ)⁻¹) • (1:Op n)=
      (-(m:ℂ)⁻¹) • (overlap U*(massive U m)⁻¹):=by
  let D:Op n:=overlap U
  let M:Op n:=massive U m
  have hc:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hmass:M=D+(m:ℂ) • (1-D):=by
    unfold M D massive
    push_cast
    module
  have hR:M*M⁻¹=1:=Matrix.mul_nonsing_inv _ hM
  change (1-D)*M⁻¹-(m:ℂ)⁻¹ • (1:Op n)=(-(m:ℂ)⁻¹) • (D*M⁻¹)
  calc
    _=((1-D)-(m:ℂ)⁻¹ • M)*M⁻¹:=by simp only [Matrix.sub_mul,Matrix.smul_mul,hR]
    _=((-(m:ℂ)⁻¹) • D)*M⁻¹:=by
      congr 1
      rw [hmass,smul_add,smul_smul,inv_mul_cancel₀ hc,one_smul]
      module
    _=_:=by rw [Matrix.smul_mul]

/-- The exact physical E-selected low replacement defect; its right
side contains the genuine small D on the selected fine spectral heights. -/
theorem actualResidualSelectedLowReplacementCore (U:Config n)(m:ℝ)(hm:0 < m)
    (hM:IsUnit (massive U m).det)(E:Op n):
    E*((1-overlap U)*(massive U m)⁻¹)-(m:ℂ)⁻¹ • E=
      (-(m:ℂ)⁻¹) • (E*overlap U*(massive U m)⁻¹):=by
  have h:=congrArg (fun X:Op n=>E*X) (actualResidualKMinusMassCore U m hm hM)
  simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc] using h


end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualResidualKMinusMassCore
#print axioms ActualU08RosterHeightCap432.actualResidualSelectedLowReplacementCore
