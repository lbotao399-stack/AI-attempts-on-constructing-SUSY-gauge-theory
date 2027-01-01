import TargetReconstruction.Rotation.ConeKernel

/-! # Scalar characters of time and of a spatial line -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

lemma time_char (u : ℝ → ℝ) (z : u 0 = 1) (b : ∀ t, 0 ≤ t → 0 ≤ u t ∧ u t ≤ 1)
    (a : ∀ s t, 0 ≤ s → 0 ≤ t → u (s+t) = u s * u t) :
    (∀ t, 0 < t → u t = 0) ∨
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t, 0 ≤ t → u t = Real.exp (-(t*E)) := by
  have mono (s t : ℝ) (hs : 0 ≤ s) (h : s ≤ t) : u t ≤ u s := by
    simpa [a s (t-s) hs (sub_nonneg.mpr h), add_sub_cancel] using
      (a s (t-s) hs (sub_nonneg.mpr h)).trans_le
        (mul_le_of_le_one_right (b s hs).1 (b _ (sub_nonneg.mpr h)).2)
  have pow (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : u (n*t) = (u t)^n := by
    induction n with
    | zero => simp [z]
    | succ n ih => rw [Nat.cast_succ, add_mul,one_mul,a _ _ (by positivity) ht,ih,pow_succ]
  by_cases l : ∃ t, 0 < t ∧ 0 < u t
  swap
  · left
    push Not at l
    exact fun t ht => le_antisymm (l t ht) (b t ht.le).1
  obtain ⟨r,hr,pr⟩ := l
  have pos (t) (ht : 0 ≤ t) : 0 < u t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (t/r)
    have h := mono _ _ ht ((div_lt_iff₀ hr).mp hn).le
    rw [pow r hr.le n] at h
    exact lt_of_lt_of_le (by positivity) h
  let L (t) := -Real.log (u t)
  have lp : 0 ≤ L 1 := neg_nonneg.mpr (Real.log_nonpos (b _ zero_le_one).1 (b _ zero_le_one).2)
  refine Or.inr ⟨L 1,lp,fun t ht => ?_⟩
  have m (s v : ℝ) (hs : 0 ≤ s) (h : s ≤ v) : L s ≤ L v :=
    neg_le_neg (Real.log_le_log (pos v (hs.trans h)) (mono s v hs h))
  have lin (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : L (n*s) = n*L s := by
    simp [L, pow s hs, Real.log_pow]
  have eq : L t = t*L 1 := by
    by_contra ne
    obtain ⟨n,hn⟩ := exists_nat_gt (L 1 / |L t - t * L 1|)
    have q := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hn
    let k := ⌊(n:ℝ)*t⌋₊
    have l : (k:ℝ) ≤ n*t := Nat.floor_le (by positivity)
    have g : (n:ℝ)*t < k + 1 := Nat.lt_floor_add_one _
    have lo := m ((k:ℝ)*1) (n*t) (by positivity) (by simpa)
    have hi := m (n*t) (((k+1:ℕ):ℝ)*1) (by positivity) (by simpa using g.le)
    rw [lin 1 zero_le_one,lin t ht] at lo
    rw [lin t ht,lin 1 zero_le_one,Nat.cast_succ] at hi
    rw [← abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), ← abs_mul,lt_abs] at q
    rcases q with q|q <;> nlinarith [mul_le_mul_of_nonneg_right l lp, mul_le_mul_of_nonneg_right g.le lp]
  rw [← eq, show -L t = Real.log (u t) by simp [L],Real.exp_log (pos t ht)]

lemma space_char (u : ℝ → ℂ) (z : u 0 = 1) (b : ∀ t, ‖u t‖ = 1)
    (a : ∀ s t, u (s+t) = u s * u t) (h : ContinuousAt u 0) :
    ∃ p : ℝ, ∀ t : ℝ, u t = cexp (t * (I*p)) := by
  have c : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have e : u = fun s => u t * u (s-t) := by funext s; rw [← a,add_sub_cancel]
    rw [e]
    exact continuousAt_const.mul (h.comp_of_eq (by fun_prop) (by simp))
  let F (t : ℝ) := ∫ x in (0:ℝ)..t, u x
  have d (t) : HasDerivAt F (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  obtain ⟨s,hs⟩ : ∃ s, F s ≠ 0 := by
    by_contra! e
    have q := (d 0).deriv
    rw [funext e, deriv_const, z] at q
    exact zero_ne_one q
  have e : u = fun t => (F (t+s) - F t) / F s := by
    funext t
    rw [eq_div_iff hs,eq_sub_iff_add_eq,add_comm]
    unfold F
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [← a]
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  let w := (u s - 1) / F s
  have du (t : ℝ) : HasDerivAt u (u t * w) t := by
    change HasDerivAt u _ _
    have q := (((d (t+s)).scomp t ((hasDerivAt_id' t).add_const s)).sub (d t)).div_const (F s)
    convert! q using 1
    · simp [w,a,← mul_div_assoc,mul_sub]
  let G (t : ℝ) := u t * cexp (-(t*w))
  have dg (t : ℝ) : HasDerivAt G 0 t := by
    convert! (du t).mul ((((hasDerivAt_id' t).ofReal_comp).mul_const w).neg.cexp) using 1
    simp; ring
  have formula (t : ℝ) : u t = cexp (t*w) := by
    have q := is_const_of_deriv_eq_zero (fun x => (dg x).differentiableAt) (fun x => (dg x).deriv) t 0
    simpa [G,z,Complex.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Complex.exp_ne_zero _)] using q
  have r := b 1
  rw [formula, ofReal_one,one_mul,norm_exp, Real.exp_eq_one_iff] at r
  refine ⟨w.im, fun t => ?_⟩
  rw [formula,show I * (w.im:ℂ) = w by simpa [r,mul_comm] using w.re_add_im]

end
end TargetReconstruction.Rotation.Cone
