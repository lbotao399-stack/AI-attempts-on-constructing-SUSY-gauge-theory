import ChargeLimit.MassScale

/-! The comparison for ordered coordinate products includes
all singular vacua, repeated indices and odd lengths. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact

lemma fill_weight [Nonempty n] {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) (l : List n)
    {A : Matrix n n ℂ} (h : ‖A‖ ≤ 1) :
    (t ^ l.length)^4 * ‖(fill l A).det‖^2 ≤ weight (t^2) A := by
  induction l using List.twoStepInduction generalizing A with
  | nil => simpa only [List.length_nil,pow_zero,one_pow,one_mul,fill] using determinant_le (t^2) h
  | singleton =>
    rw [fill,Matrix.det_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact norm_nonneg _
  | cons_cons p q l ih _ =>
    rw [fill]
    split
    · rw [Matrix.det_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact norm_nonneg _
    next hp =>
      have hne : p ≠ q := fun e => hp (List.mem_cons.mpr (.inl e))
      have hb := ih (replace_bound hne h)
      refine le_trans ?_ (replace_le hne (sq_pos_of_pos ht) (by nlinarith) A)
      rw [List.length_cons,List.length_cons,pow_succ,pow_succ]
      convert mul_le_mul_of_nonneg_left hb (show 0 ≤ (t^2)^4 by positivity) using 1
      ring

theorem word_weight {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) (l : List (Component N))
    {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) :
    (t ^ l.length * ‖value A (word l)‖)^4 ≤ weight (t^2) A := by
  rw [value,fill_exact,mul_pow,show ∀ x : ℂ, ‖x‖^4 = (‖x‖^2)^2 from fun x => pow_mul _ 2 2,
    Minor.norm_sq (fill_alt l ha)]
  exact fill_weight ht hl l h

end ChargeLimit.MassBound
