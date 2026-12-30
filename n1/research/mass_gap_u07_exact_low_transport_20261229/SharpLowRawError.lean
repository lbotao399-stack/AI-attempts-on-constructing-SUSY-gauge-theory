import XuGap.SharpLowRawIterate

/-!
# Truncation, pass band error and noise at the measured output

The iteration bound takes the error of the filter on the vector
under test. It needs no operator comparison outside that band.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y]
    (A : E →ₗ[ℂ] Y) (F : E →ₗ[ℂ] E)

theorem raw_residual (x : E) (j : ℕ) :
    x - iterate A F (j+1) (A x) =
      missing A (F (x - iterate A F j (A x))) + missing A (x-F x) := by
  rw [iterate_succ,map_sub,map_sub,map_sub,← sub_sub,← missing_eq]
  abel

variable {A F} {c δ : ℝ} (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
    (h : Budget A F c) (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ δ) {x : E} (hx : ‖x-F x‖ ≤ δ * ‖x‖)
include ha h hc hc' hx hd

theorem Budget.error (j : ℕ) :
    ‖x - iterate A F j (A x)‖ ≤ (c^j + δ/(1-c)) * ‖x‖ := by
  have hp := sub_pos.mpr hc'
  induction j with
  | zero =>
    rw [iterate_zero,sub_zero,pow_zero,add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hd hp.le) (norm_nonneg _))
  | succ j ih =>
    rw [raw_residual]
    have he : (1-c) * (δ/(1-c)) = δ := mul_div_cancel₀ _ hp.ne'
    refine (norm_add_le _ _).trans ((add_le_add
      ((h.contraction ha hc _).trans (mul_le_mul_of_nonneg_left ih hc))
      ((missing_contract ha _).trans hx)).trans_eq ?_)
    rw [pow_succ]
    linarith only [congrArg (fun t : ℝ => t * ‖x‖) he]

theorem Budget.noise (j : ℕ) (r : Y) :
    ‖x - iterate A F j (A x + r)‖ ≤
      (c^j + δ/(1-c)) * ‖x‖ + ‖iterate A F j r‖ := by
  rw [map_add,← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h.error ha hc hc' hd hx j) le_rfl)

#print axioms XuGap.SharpLow.raw_residual
#print axioms XuGap.SharpLow.Budget.error
#print axioms XuGap.SharpLow.Budget.noise

end XuGap.SharpLow
