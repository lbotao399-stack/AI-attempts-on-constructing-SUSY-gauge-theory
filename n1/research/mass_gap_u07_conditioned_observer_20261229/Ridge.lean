import PairObserver.FinalView
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Regularized reconstruction at every rank. The factor one half does not involve a Gram floor. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace ComplexOrder
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
variable (A : Matrix γ ι ℂ)

def guard := 1 + Aᴴ * A

def shrink := (guard A)⁻¹

omit [DecidableEq γ] in
theorem guard_pos : (guard A).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)

omit [DecidableEq γ] in
theorem shrink_real : (shrink A)ᴴ = shrink A :=
  (guard_pos A).inv.isHermitian

omit [DecidableEq γ] in
theorem shrink_left : shrink A * guard A = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (guard_pos A).isUnit)

omit [DecidableEq γ] in
theorem shrink_right : guard A * shrink A = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (guard_pos A).isUnit)

omit [DecidableEq γ] in
theorem guard_energy (y : vec ι) :
    ‖y‖^2 + ‖act A y‖^2 = (⟪y,act (guard A) y⟫_ℂ).re := by
  classical
  have a : act (guard A) y = y + act Aᴴ (act A y) := by
    rw [← compose]
    have c : act (guard A) y = act (1 : Matrix ι ι ℂ) y + act (Aᴴ*A) y := by
      simp [act,guard]
    rw [c,unit_act]
  have b : ⟪act A y,act A y⟫_ℂ = ⟪y,act Aᴴ (act A y)⟫_ℂ := by
    unfold act
    rw [toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
  rw [a,inner_add_right,← b,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  change _ = ((‖y‖:ℂ)^2+(‖act A y‖:ℂ)^2).re
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]

omit [DecidableEq γ] in
theorem shrink_energy (x : vec ι) :
    ‖act (shrink A) x‖^2 + ‖act A (act (shrink A) x)‖^2 ≤ ‖act (shrink A) x‖ * ‖x‖ := by
  rw [guard_energy,← compose,shrink_right,unit_act]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

omit [DecidableEq γ] in
theorem shrink_contract : ‖shrink A‖ ≤ 1 := by
  apply operator_test _ zero_le_one
  intro x
  nlinarith only [shrink_energy A x, sq_nonneg (‖act A (act (shrink A) x)‖),
    sq_nonneg (‖x‖-‖act (shrink A) x‖)]

omit [DecidableEq γ] in
theorem shrink_gain : ‖A * shrink A‖ ≤ 1/2 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖act _ x‖ ≤ 1/2 * ‖x‖
  rw [compose]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [shrink_energy A x, sq_nonneg (‖x‖-2*‖act (shrink A) x‖)]

#print axioms PairObserver.guard
#print axioms PairObserver.shrink
#print axioms PairObserver.guard_pos
#print axioms PairObserver.shrink_real
#print axioms PairObserver.shrink_left
#print axioms PairObserver.shrink_right
#print axioms PairObserver.guard_energy
#print axioms PairObserver.shrink_energy
#print axioms PairObserver.shrink_contract
#print axioms PairObserver.shrink_gain

end PairObserver
end
