import ChargeSquare.Action

/-! The commutator with the opposite chirality vanishes on the original smooth domain. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeDag.Charges
variable {T : Theory}

theorem normal (hf : Fields T) (sp : ChargeSpinT T) (ca : ChargeActionT T)
    (mix : ∀ V, T.δ 0 (T.δb 0 V) + T.δb 0 (T.δ 0 V) = (T.a : ℂ) • T.dd 0 0 V)
    (der : ∀ μ V, T.δ 0 (T.der μ V) = T.der μ (T.δ 0 V)) :
    Commute (T.Q 0 ^ 2) (T.Qb 0) := by
  apply sub_eq_zero.mp
  have ha : HasAdj (T.Q 0 ^ 2) := by
    rw [pow_two]
    exact (adj_Q ca 0).mul (adj_Q ca 0)
  have hb := adj_Qb ca 0
  refine zero_of_move hf ((ha.mul hb).sub (hb.mul ha)) ?_ fun V h => ⟨T.field (T.par V) h, ?_⟩
  · simp [(ca.vacuum 0).1, (ca.vacuum 0).2, pow_two]
  · have m (U : T.L) : T.Qb 0 * T.field U h =
        T.field (T.par U) h * T.Qb 0 + T.field (T.δb 0 U) h := by
      rw [← (ca.variation 0 U h).2]; abel
    rw [sub_mul, mul_assoc, mul_assoc, m, square_action sp ca V,
      mul_add, mul_add, ← mul_assoc, ← mul_assoc, square_action sp ca (T.par V), m V,
      square_action sp ca (T.δb 0 V), m ((T.δ 0 ^ 2) V), commute_parity sp,
      commute_variations mix der]
    simp only [add_mul, mul_sub, mul_assoc]
    abel

theorem adjoint_square (ca : ChargeActionT T) (w v : T.U.smooth) :
    ⟪(w : T.H), ((T.Qb 0 ^ 2) v : T.H)⟫_ℂ =
      ⟪((T.Q 0 ^ 2) w : T.H), (v : T.H)⟫_ℂ := by
  simp only [pow_two, Module.End.mul_apply, ca.star, neg_neg]

end ChargeSquare

#print axioms ChargeSquare.normal
#print axioms ChargeSquare.adjoint_square
