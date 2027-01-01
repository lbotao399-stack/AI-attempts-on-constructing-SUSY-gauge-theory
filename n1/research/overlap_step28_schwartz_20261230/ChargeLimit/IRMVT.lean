import ChargeLimit.ScreenJetAlgebra

/-! A symmetric second-difference estimate from a bound on curvature variation. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

variable {f f' f'' : ℝ → ℝ} {s t C a : ℝ}

lemma variation (ht : 0 ≤ t) (hs : |s| ≤ t)
    (hf : ∀ v, |v| ≤ t → HasDerivAt f (f' v) v)
    (hb : ∀ v, |v| ≤ t → |f' v| ≤ C) : |f s - f 0| ≤ C * |s| := by
  have he := (convex_Icc (-t) t).norm_image_sub_le_of_norm_deriv_le
    (𝕜:=ℝ) (f:=f) (C:=C)
    (fun x h => (hf x (abs_le.mpr h)).differentiableAt)
    (fun x h => by rw [(hf x (abs_le.mpr h)).deriv,Real.norm_eq_abs]; exact hb x (abs_le.mpr h))
    (abs_le.mp (show |(0:ℝ)| ≤ t by simpa using ht)) (abs_le.mp hs)
  simpa [Real.norm_eq_abs] using he

lemma line_error (ht : 0 ≤ t) (hs : |s| ≤ t) (hc : 0 ≤ C)
    (hf : ∀ v, |v| ≤ t → HasDerivAt f (f' v) v)
    (hg : ∀ v, |v| ≤ t → HasDerivAt f' (f'' v) v)
    (hb : ∀ v, |v| ≤ t → |f'' v - 2*a| ≤ C) :
    |f s - f 0 - f' 0*s - a*s^2| ≤ C * t^2 := by
  let g (x : ℝ) := f' x - 2*a*x
  let k (x : ℝ) := f x - f' 0*x - a*x^2
  have hd (v : ℝ) (h : |v| ≤ t) : HasDerivAt g (f'' v - 2*a) v := by
    simpa [g] using (hg v h).fun_sub ((hasDerivAt_id' v).const_mul (2*a))
  have hh (v : ℝ) (h : |v| ≤ t) : |g v - f' 0| ≤ C*t := by
    have he := (variation ht h hd hb).trans (mul_le_mul_of_nonneg_left h hc)
    simpa [g] using he
  have hk (v : ℝ) (h : |v| ≤ t) : HasDerivAt k (g v - f' 0) v := by
    apply (((hf v h).fun_sub ((hasDerivAt_id' v).const_mul (f' 0))).fun_sub
      (((hasDerivAt_id' v).pow 2).const_mul a)).congr_deriv
    simp [g]
    ring
  have he := variation ht hs hk hh
  rw [show k s - k 0 = f s - f 0 - f' 0*s - a*s^2 by unfold k; ring] at he
  exact (he.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq (by ring)

end ChargeLimit.Infrared
