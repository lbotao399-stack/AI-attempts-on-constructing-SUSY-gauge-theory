import XuGap.Sprint04Jacobi

/-! A pressure estimate for the full quadratic determinant under endpoint
smallness. A volume factor never multiplies the common quadratic. -/
noncomputable section
open scoped InnerProduct
open ContinuousLinearMap Set
namespace XuGap.Sprint04
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem TraceBound.right {A : Op E} {r : ℝ} (h : TraceBound A r) (B : Op E) :
    TraceBound (A * B) (r * ‖B‖) := by
  have hr := (norm_nonneg _).trans h.op
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h.op (norm_nonneg _))
  · intro T
    rw [mul_assoc, mul_assoc]
    exact (h.test _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hr)

variable [CompleteSpace E]

theorem quadratic_difference [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    {C D K L : Op E} {a m r : ℝ} (ha : 0 ≤ a)
    (hD : Columns b D a) (htr : TraceBound (D - C) r)
    (hK : LocalDefect b (L - K) m) :
    TraceBound (D * L - C * K) (a * m + r * ‖K‖) := by
  have hi : Columns b ((1 : Op E)†) 1 := by
    intro i
    rw [show (1 : Op E)† = 1 from star_one _, one_apply, b.norm_eq_one]
  have hk := trace_local b ha zero_le_one hD hK hi
  rw [mul_one, mul_one] at hk
  have he : D * L - C * K = D * (L - K) + (D - C) * K := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [he]
  exact hk.add (htr.right K)

theorem small_inverse {M : Op E} {q : ℝ} (hm : ‖M‖ ≤ q) (hq : q < 1) :
    ∃ R : Op E, R * (1 + M) = 1 ∧ (1 + M) * R = 1 ∧ ‖R‖ ≤ (1 - q)⁻¹ := by
  let u := Units.oneSub (-M) (by rw [norm_neg]; exact hm.trans_lt hq)
  have hu : (u : Op E) = 1 + M := by
    change (1 : Op E) - -M = _
    rw [sub_neg_eq_add]
  let R : Op E := ↑u⁻¹
  have hr : (1 + M) * R = 1 := by rw [← hu]; exact u.mul_inv
  refine ⟨R, by rw [← hu]; exact u.inv_mul, hr, ?_⟩
  have hpos := sub_pos.mpr hq
  refine R.opNorm_le_bound (inv_nonneg.mpr hpos.le) fun x => ?_
  rw [le_inv_mul_iff₀ hpos]
  have he : R x + M (R x) = x := by
    change ((1 + M) * R) x = (1 : Op E) x
    rw [hr]
  have ht : ‖R x‖ ≤ ‖x‖ + ‖M (R x)‖ := by
    calc
      _ = ‖x - M (R x)‖ := by rw [← eq_sub_iff_add_eq.mpr he]
      _ ≤ _ := norm_sub_le _ _
  have hM := (M.le_opNorm (R x)).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  linarith

theorem small_resolvent {C K : Op E} {q : ℝ} (hm : ‖C * K‖ ≤ q) (hq : q < 1) :
    ∃ R : Op E, Resolvent C K R ∧ ‖R‖ ≤ (1 - q)⁻¹ := by
  obtain ⟨R, hl, hr, hb⟩ := small_inverse hm hq
  exact ⟨R, ⟨hl, hr⟩, hb⟩

theorem small_nonzero {M : Op E} {q : ℝ} (hm : ‖M‖ ≤ q) (hq : q < 1) :
    detOp (1 + M) ≠ 0 := by
  obtain ⟨R, hr, _, _⟩ := small_inverse hm hq
  have h := detOp_mul R (1 + M)
  rw [hr, detOp_one] at h
  intro he
  rw [he, mul_zero] at h
  exact one_ne_zero h

omit [CompleteSpace E] in
theorem small_segment {M N : Op E} {q x : ℝ}
    (hm : ‖M‖ ≤ q) (hn : ‖N‖ ≤ q) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖M + (x : ℂ) • (N - M)‖ ≤ q := by
  have he : M + (x : ℂ) • (N - M) = ((1 - x : ℝ) : ℂ) • M + (x : ℂ) • N := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [_root_.norm_smul ((1 - x : ℝ) : ℂ) M, _root_.norm_smul (x : ℂ) N, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.1,
    Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
  calc
    _ ≤ (1 - x) * q + x * q := add_le_add
      (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx.2)) (mul_le_mul_of_nonneg_left hn hx.1)
    _ = q := by ring

theorem determinant_pressure [FiniteDimensional ℂ E] {M N : Op E} {q r : ℝ}
    (hm : ‖M‖ ≤ q) (hn : ‖N‖ ≤ q) (hq : q < 1) (htr : TraceBound (N - M) r) :
    detOp (1 + M) ≠ 0 ∧ detOp (1 + N) ≠ 0 ∧
    |Real.log ‖detOp (1 + N)‖ - Real.log ‖detOp (1 + M)‖| ≤ r * (1 - q)⁻¹ := by
  refine ⟨small_nonzero hm hq, small_nonzero hn hq, ?_⟩
  have hi (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ U : Op E, U * along (1 + M) (N - M) x = 1 ∧ ‖U‖ ≤ (1 - q)⁻¹ := by
    obtain ⟨U, hu, _, hU⟩ := small_inverse (small_segment hm hn hx) hq
    exact ⟨U, by rw [along, add_assoc]; exact hu, hU⟩
  have h := path_pressure htr (small_nonzero hm hq) hi
  rw [add_assoc, add_sub_cancel] at h
  exact h

theorem quadratic_pressure [Fintype ι] [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ E)
    {C D K L : Op E} {a m r q : ℝ} (ha : 0 ≤ a)
    (hD : Columns b D a) (htr : TraceBound (D - C) r)
    (hK : LocalDefect b (L - K) m)
    (hm : ‖C * K‖ ≤ q) (hn : ‖D * L‖ ≤ q) (hq : q < 1) :
    detOp (1 + C * K) ≠ 0 ∧ detOp (1 + D * L) ≠ 0 ∧
    |Real.log ‖detOp (1 + D * L)‖ - Real.log ‖detOp (1 + C * K)‖| ≤
      (a * m + r * ‖K‖) * (1 - q)⁻¹ :=
  determinant_pressure hm hn hq (quadratic_difference b ha hD htr hK)

end XuGap.Sprint04

#print axioms XuGap.Sprint04.TraceBound.right
#print axioms XuGap.Sprint04.quadratic_difference
#print axioms XuGap.Sprint04.small_inverse
#print axioms XuGap.Sprint04.small_resolvent
#print axioms XuGap.Sprint04.small_nonzero
#print axioms XuGap.Sprint04.small_segment
#print axioms XuGap.Sprint04.determinant_pressure
#print axioms XuGap.Sprint04.quadratic_pressure
