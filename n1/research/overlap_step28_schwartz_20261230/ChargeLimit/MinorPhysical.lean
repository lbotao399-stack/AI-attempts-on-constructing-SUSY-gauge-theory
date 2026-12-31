import ChargeLimit.MinorDet

/-! The actual charge-conjugated overlap is an alternating contraction,
including the entire real mass interval from minus one to one. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator

lemma charge_unit (N : ℕ+) : star (C N) * C N = 1 := by
  have he : star (C N) = ((C N).map star)ᵀ := rfl
  rw [he,C,spin_conj,charge_conj,charge_transpose,neg_mul,field_square,neg_neg]

theorem physical (cut : Lattice N) (U : GaugeField N) (hu : Paper.Regular U)
    {m : ℝ} (hm : |m| ≤ 1) :
    (C N * massive cut U m)ᵀ = -(C N * massive cut U m) ∧
      ‖C N * massive cut U m‖ ≤ 1 := by
  constructor
  · rw [C,Matrix.transpose_mul,charge_transpose,Matrix.mul_neg,massive_transpose cut U hu]
  obtain ⟨V,hV,_,e⟩ := massive_form cut U hu m
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [norm_of_unitary (charge_unit N),one_mul,e]
  refine (norm_add_le _ _).trans ?_
  obtain ⟨h1,h2⟩ := abs_le.mp hm
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_one,norm_of_unitary hV,
    abs_of_nonneg (show 0 ≤ (1+m)/2 by linarith),
    abs_of_nonneg (show 0 ≤ (1-m)/2 by linarith)]
  linarith

theorem massless_bound (cut : Lattice N) (U : GaugeField N) (hu : Paper.Regular U) :
    (C N * overlap cut U)ᵀ = -(C N * overlap cut U) ∧ ‖C N * overlap cut U‖ ≤ 1 := by
  rw [← massless]
  exact physical cut U hu (by norm_num)

end ChargeLimit.Minor
