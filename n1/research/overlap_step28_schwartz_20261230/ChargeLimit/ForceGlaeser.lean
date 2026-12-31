import ChargeLimit.ForceSine

/-! A nonnegative coefficient keeps a square-root factor after one
unscaled differentiation. The second derivative needs only an upper bound. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {f d q : ℝ → ℝ} {M : ℝ}

lemma supporting (h : ∀ x, HasDerivAt f (d x) x) (hd : Antitone d) (x : ℝ) :
    f x ≤ f 0 + d 0 * x := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun y => (h y).continuousAt
  rcases lt_trichotomy x 0 with h₀|rfl|h₀
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f d h₀ c.continuousOn (fun y _ => h y)
    have k := (eq_div_iff (sub_pos.mpr h₀).ne').mp e
    nlinarith [mul_le_mul_of_nonneg_right (hd ht.2.le) (sub_pos.mpr h₀).le]
  · simp
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f d h₀ c.continuousOn (fun y _ => h y)
  have k := (eq_div_iff (sub_pos.mpr h₀).ne').mp e
  nlinarith [mul_le_mul_of_nonneg_right (hd ht.1.le) h₀.le]

lemma quadratic (h : ∀ x, HasDerivAt f (d x) x) (k : ∀ x, HasDerivAt d (q x) x)
    (b : ∀ x, q x ≤ M) (x : ℝ) : f x ≤ f 0 + d 0 * x + M / 2 * x^2 := by
  have g (t : ℝ) : HasDerivAt (fun s => f s - M/2 * s^2) (d t - M*t) t := by
    apply ((h t).sub (((hasDerivAt_id' t).pow 2).const_mul (M/2))).congr_deriv
    norm_num; ring
  have u (t : ℝ) : HasDerivAt (fun s => d s - M*s) (q t-M) t := by
    simpa only [mul_one] using! (k t).fun_sub ((hasDerivAt_id' t).const_mul M)
  have m : Antitone (fun s => d s - M*s) := by
    refine antitone_of_deriv_nonpos (fun t => (u t).differentiableAt) fun t => ?_
    rw [(u t).deriv]; exact sub_nonpos.mpr (b t)
  have e := supporting g m x
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at e
  exact sub_le_iff_le_add.mp e

theorem glaeser (hf : ∀ x, 0 ≤ f x) (h : ∀ x, HasDerivAt f (d x) x)
    (k : ∀ x, HasDerivAt d (q x) x) (b : ∀ x, q x ≤ M) (hm : 0 < M) :
    d 0 ^ 2 ≤ 2 * M * f 0 := by
  have l := (hf (-d 0/M)).trans (quadratic h k b (-d 0/M))
  field_simp at l
  nlinarith

end ChargeLimit.Force
