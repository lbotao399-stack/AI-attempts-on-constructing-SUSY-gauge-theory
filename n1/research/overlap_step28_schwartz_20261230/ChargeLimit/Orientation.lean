import ChargeLimit.Frames

/-! Uniform control of the translated light cones meeting a fixed
compact set. Proper time orientation matters even on null rays. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Physical.Frames

lemma cone_bound {x : X} (h : 0 ≤ lorentzForm x x) : ‖x‖ ≤ 2 * |x 3| := by
  have hs : ‖space x‖ ≤ |x 3| := le_of_not_gt fun hh => (lorentz_neg hh).not_ge h
  have hx (i : Fin 4) : ‖x i‖ ≤ |x 3| := by
    cases i using Fin.lastCases with
    | last => exact (Real.norm_eq_abs _).le
    | cast i => exact (norm_le_pi_norm (space x) i).trans hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans ?_
  norm_num [mul_pow]

lemma tip {x : X} (h : 0 ≤ lorentzForm x x) (he : x 3 = 0) : x = 0 := by
  apply norm_le_zero_iff.mp
  simpa [he] using cone_bound h

lemma forward_time (A : Spin) : 0 < lorentz A 3 3 := by
  have h : 0 ≤ lorentz A 3 3 := by
    have hh (i : Fin 2) : 0 ≤ ((A.val * A.valᴴ) i i).re := by
      rw [Matrix.mul_apply,Complex.re_sum]
      apply Finset.sum_nonneg
      intro j _
      rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    simpa [lorentz,metric,sigma,Matrix.trace_fin_two] using
      (div_nonneg (add_nonneg (hh 0) (hh 1)) (by norm_num : (0:ℝ) ≤ 2))
  refine h.lt_of_ne ?_
  intro hz
  let e : X := EuclideanSpace.single 3 1
  have hq : 0 ≤ lorentzForm (L A e) (L A e) := by
    rw [quadratic,lorentzForm_at]
    norm_num [e,Fin.sum_univ_three]
  have he := tip hq ((L_col A 3 3).trans hz.symm)
  have hv := (L A).injective (he.trans (map_zero _).symm)
  have hc := congrArg (fun x : X => x 3) hv
  simp [e] at hc

theorem forward (A : Spin) {v : X} (h : 0 ≤ lorentzForm v v) (hv : 0 < v 3) :
    0 < L A v 3 := by
  by_contra! hb
  let t := -(L A v 3) / lorentz A 3 3
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hb) (forward_time A).le
  have hh : 0 ≤ lorentzForm (v + atTime t : X) (v + atTime t : X) := by
    rw [lorentzForm_at] at h ⊢
    have he : ∀ i : Fin 3, atTime t i.castSucc = 0 :=
      fun i => congrFun (space_atTime t) i
    simp only [PiLp.add_apply,time_atTime,he,add_zero]
    nlinarith
  have hz : L A (v + atTime t) 3 = 0 := by
    rw [map_add,PiLp.add_apply,atTime,map_smul,PiLp.smul_apply,smul_eq_mul,L_col]
    unfold t
    rw [div_mul_cancel₀ _ (forward_time A).ne',add_neg_cancel]
  have he := tip (hh.trans_eq (quadratic A _).symm) hz
  have hv' := (L A).injective (he.trans (map_zero _).symm)
  have hc := congrArg (fun x : X => x 3) hv'
  simp only [PiLp.add_apply,time_atTime,PiLp.zero_apply] at hc
  linarith

theorem backward (A : Spin) {v : X} (h : 0 ≤ lorentzForm v v) (hv : v 3 < 0) :
    L A v 3 < 0 := by
  have he : 0 ≤ lorentzForm (-v) (-v) := by simpa [lorentzForm] using h
  simpa using forward A he (by simpa)

lemma op_bound (A : Spin) (x : X) :
    ‖L A x‖ ≤ ‖(L A).toContinuousLinearMap‖ * ‖x‖ :=
  (L A).toContinuousLinearMap.le_opNorm x

lemma event_bound {x : X} {r : ℝ} (hx : ‖x‖ ≤ r) (a : X) (A : Spin) :
    ‖event a A x‖ ≤ ‖a‖ + ‖(L A).toContinuousLinearMap‖ * r :=
  (norm_add_le _ _).trans (add_le_add le_rfl
    ((op_bound A x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))

def same_end (M s t : ℝ) : Prop := M < s ∧ M < t ∨ s < -M ∧ t < -M

private lemma same_end_scalar {r M c d : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ R : ℝ, 0 < R ∧ ∀ u v w s t y z : ℝ,
      R ≤ u → u ≤ v+r → v ≤ 2*|s| → v ≤ c*w → w ≤ 2*|t| →
      |y| ≤ r → |z| ≤ d → (0 < s → 0 < t) → (s < 0 → t < 0) →
      same_end M (s+y) (t+z) := by
  refine ⟨r + 2*(M+r) + c*(2*(M+d)) + 1,by positivity,?_⟩
  intro u v w s t y z hx hu hv hw hq hy hz hf hb
  have hs : M+r < |s| := by
    linarith only [hx,hu,hv,mul_nonneg hc (show 0 ≤ 2*(M+d) by positivity)]
  have ht : M+d < |t| := by
    by_contra! he
    have h : w ≤ 2*(M+d) := hq.trans (by gcongr)
    linarith only [hx,hu,hw,mul_le_mul_of_nonneg_left h hc,hr,hM]
  rw [abs_le] at hy hz
  rcases lt_abs.mp hs with hp|hp
  · rw [abs_of_pos (hf (by linarith))] at ht
    exact Or.inl ⟨by linarith,by linarith⟩
  · rw [abs_of_neg (hb (by linarith))] at ht
    exact Or.inr ⟨by linarith,by linarith⟩

/-- For points causally related to a fixed ball, far enough away the
two clocks have gone through the same end of their support. -/
theorem same_end_of_far (a : X) (A : Spin) (r M : ℝ) (hr : 0 ≤ r) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ x y : X, ‖y‖ ≤ r → R ≤ ‖x‖ →
      0 ≤ lorentzForm (x-y:X) (x-y:X) → same_end M (x 3) (event a A x 3) := by
  let c := ‖(L A⁻¹).toContinuousLinearMap‖
  let d := ‖a‖ + ‖(L A).toContinuousLinearMap‖ * r
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr)
  obtain ⟨R,hR,h⟩ := same_end_scalar hr hM hc hd
  refine ⟨R,hR,?_⟩
  intro x y hy hx hxy
  have hn : ‖x‖ ≤ ‖x-y‖ + r :=
    (sub_le_iff_le_add.mp (norm_sub_norm_le x y)).trans (add_le_add le_rfl hy)
  have hw : ‖x-y‖ ≤ c * ‖L A (x-y)‖ := by
    simpa only [inverse] using op_bound A⁻¹ (L A (x-y))
  have he : L A (x-y) 3 + event a A y 3 = event a A x 3 := by
    rw [map_sub,PiLp.sub_apply,event,event,PiLp.add_apply,PiLp.add_apply]
    abel
  have he' : (x-y) 3 + y 3 = x 3 := by rw [PiLp.sub_apply,sub_add_cancel]
  have hs := h _ _ _ ((x-y) 3) (L A (x-y) 3) (y 3) (event a A y 3)
    hx hn (cone_bound hxy) hw (cone_bound (hxy.trans_eq (quadratic A (x-y)).symm))
    ((time_le y).trans hy) ((time_le _).trans (event_bound hy a A))
    (forward A hxy) (backward A hxy)
  rwa [he,he'] at hs

end ChargeLimit.Physical.Frames
