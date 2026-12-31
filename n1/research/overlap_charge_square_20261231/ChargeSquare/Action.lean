import LatticeDag.Charges

/-! The square acts by an ordinary commutator. Only odd covariance under parity is required. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeDag.Charges

variable {T : Theory}

theorem square_action (sp : ChargeSpinT T) (ca : ChargeActionT T)
    (V) (h : Test) :
    T.Q 0 ^ 2 * T.field V h =
      T.field V h * T.Q 0 ^ 2 + T.field ((T.δ 0 ^ 2) V) h := by
  have d := pair_move (fun V h => (ca.variation 0 V h).1) (fun V h => (ca.variation 0 V h).1)
    (par_δ sp 0) (par_δ sp 0) V h
  simp only [add_mul, mul_add, map_add, LinearMap.add_apply] at d
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  simp only [two_smul, pow_two, Module.End.mul_apply]
  rw [d]
  abel

theorem commute_variations
    (mixed : ∀ V, T.δ 0 (T.δb 0 V) + T.δb 0 (T.δ 0 V) = (T.a : ℂ) • T.dd 0 0 V)
    (der : ∀ μ V, T.δ 0 (T.der μ V) = T.der μ (T.δ 0 V)) (V : T.L) :
    (T.δ 0 ^ 2) (T.δb 0 V) = T.δb 0 ((T.δ 0 ^ 2) V) := by
  have dd : T.δ 0 (T.dd 0 0 V) = T.dd 0 0 (T.δ 0 V) := by
    simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, der]
  have e := congrArg (T.δ 0) (mixed V)
  rw [map_add, map_smul, dd, ← mixed (T.δ 0 V), add_comm _ (T.δb 0 _)] at e
  exact add_right_cancel e

theorem commute_parity (sp : ChargeSpinT T) (V : T.L) :
    (T.δ 0 ^ 2) (T.par V) = T.par ((T.δ 0 ^ 2) V) := by
  simp only [pow_two, Module.End.mul_apply, par_δ sp, map_neg, neg_neg]

end ChargeSquare

#print axioms ChargeSquare.square_action
#print axioms ChargeSquare.commute_variations
#print axioms ChargeSquare.commute_parity
