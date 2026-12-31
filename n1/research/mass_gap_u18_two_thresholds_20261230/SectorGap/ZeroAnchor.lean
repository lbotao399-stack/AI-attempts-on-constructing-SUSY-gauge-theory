import SectorGap.ZeroControl

/-!
# One ordinary witness exactly when the zero count is a volume cost

No fixed center or separation between the zeros is required.
The forward direction produces a nonnegative real node of the
preassigned grid. The converse allows any witness in the eighth.
-/

noncomputable section
open Metric Set
namespace SectorGap.ZeroGrid.Chart

variable {R : ℝ} {A : ℂ → ℂ} (C : Chart R A)

theorem inside (p : 0 < R) {x : ℝ} (h : |x| ≤ R/8) :
    (x:ℂ) ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem node (p : 0 < R) :
    ∃ k ≤ C.n, let x := 2 * R * ((k:ℝ) / (16 * (C.n:ℝ)))
               |x| ≤ R / 8 ∧ Real.exp (-(loss * C.n)) ≤ ‖C.adjusted A x‖ := by
  obtain ⟨k,hk,b⟩ := witness C.inner
  let t := (k:ℝ) / (16 * (C.n:ℝ))
  have tl : 0 ≤ t := b.1
  have tu : t ≤ 1/16 := b.2.1
  have x : |2 * R * t| ≤ R / 8 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  refine ⟨k,hk,x,?_⟩
  have id : coord R ((2 * R * t:ℝ) : ℂ) = (t:ℂ) := by
    rw [coord,Complex.ofReal_mul,mul_comm]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [C.actual p (inside p x),zeros,id]
  exact b.2.2

theorem of_count (p : 0 < R) {V K : ℝ} (c : C.n ≤ K * V) :
    ∃ x : ℝ, |x| ≤ R / 8 ∧ Real.exp (-(loss * K * V)) ≤ ‖C.adjusted A x‖ := by
  obtain ⟨k,_,u⟩ := C.node p
  refine ⟨_,u.1,le_trans (Real.exp_le_exp.mpr ?_) u.2⟩
  rw [mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left c loss_pos.le)

theorem count (p : 0 < R) {V K : ℝ}
    (w : ∃ x : ℝ, |x| ≤ R / 8 ∧ Real.exp (-(K * V)) ≤ ‖C.adjusted A x‖) :
    (C.n:ℝ) ≤ (K / gain) * V := by
  obtain ⟨x,hx,b⟩ := w
  have s : ‖coord R (x:ℂ)‖ ≤ 1/16 := by
    rw [coord_norm p,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    linarith
  rw [C.actual p (inside p hx)] at b
  have h := b.trans ((small C.inner s).trans_eq (gain_exact C.n))
  rw [Real.exp_le_exp,neg_le_neg_iff] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ gain_pos]
  linarith

end SectorGap.ZeroGrid.Chart

#print axioms SectorGap.ZeroGrid.Chart.inside
#print axioms SectorGap.ZeroGrid.Chart.node
#print axioms SectorGap.ZeroGrid.Chart.of_count
#print axioms SectorGap.ZeroGrid.Chart.count
