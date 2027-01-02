import TargetThinPressure.OneMass

/-! The small mass radius is expressed using the actual grid side. Its inverse has slow growth whenever the exponent is sublinear in that side. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
open TargetThinPolynomials TargetThinVolume TargetReconstruction Filter Topology
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m : ℕ} {c : SU2 → ℝ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
variable {z x : ℕ → ℝ} {d : ℝ}

def radius (d k x : ℝ) : ℝ := (d/k)^2 * Real.exp (-Real.sqrt x)

theorem radius_live (hd : 0 < d) (hz : Tendsto z atTop atTop) :
    ∀ᶠ n in atTop, 0 < radius d (z n) (x n) ∧ radius d (z n) (x n) ≤ 1 := by
  filter_upwards [hz.eventually (eventually_ge_atTop d)] with n hn
  have hpos := hd.trans_le hn
  unfold radius
  refine ⟨by positivity,mul_le_one₀ ?_ (by positivity) ?_⟩
  · exact pow_le_one₀ (by positivity) ((div_le_one hpos).mpr hn)
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem radius_inverse (d : ℝ) (hz : Tendsto z atTop atTop)
    (hx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Real.sqrt (x n) ≤ ε * z n) :
    slow z (fun n => (radius d (z n) (x n))⁻¹) := by
  have hs : slow z (fun n => Real.exp (Real.sqrt (x n))) := by
    intro ε he
    filter_upwards [hx ε he] with n hn
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hn
  have hk : slow z z := by simpa only [Real.rpow_one] using slow.real_pow hz 1
  have h := ((hk.mul (slow.const hz d⁻¹)).pow hz 2).mul hs
  simpa only [radius, mul_inv, ← inv_pow, inv_div, Real.exp_neg, inv_inv, div_eq_mul_inv,
    mul_comm] using h

theorem sublinear_sqrt (hz : Tendsto z atTop atTop) {C : ℝ}
    (hx : ∀ᶠ n in atTop, x n ≤ C * z n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, Real.sqrt (x n) ≤ ε * z n := by
  filter_upwards [hx, hz.eventually (eventually_ge_atTop (C / ε^2)),
      hz.eventually (eventually_ge_atTop 0)] with n hn hb h₀
  have h₁ := (div_le_iff₀ (sq_pos_of_pos he)).mp hb
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, hn.trans
    ((mul_le_mul_of_nonneg_right h₁ h₀).trans_eq (by ring))⟩)

end
end TargetThinPressure

#print axioms TargetThinPressure.radius
#print axioms TargetThinPressure.radius_live
#print axioms TargetThinPressure.radius_inverse
#print axioms TargetThinPressure.sublinear_sqrt
