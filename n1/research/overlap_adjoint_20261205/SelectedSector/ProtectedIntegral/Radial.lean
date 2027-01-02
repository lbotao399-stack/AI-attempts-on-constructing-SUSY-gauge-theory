import ObservedIntegral.Actual

/-! Physical smooth radial cutoffs, their exact endpoints, the injective collar, and nesting on a neighborhood of the entire closed support. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open FrozenLog (square square_scale)
open InteriorJets (fixed fixed_smooth)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {c d t D B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}

def cutoff (c t : ℝ) (v : Fin 3 → ℝ) : ℂ :=
  ↑(fixed c (2*c) (t⁻¹ • v))

theorem smooth (c t : ℝ) : ContDiff ℝ ∞ (cutoff c t) :=
  Complex.ofRealCLM.contDiff.comp (fixed_smooth.comp (contDiff_id.const_smul t⁻¹))

theorem unit (c t : ℝ) (v : Fin 3 → ℝ) : ‖cutoff c t v‖ ≤ 1 := by
  have e : fixed c (2*c) (t⁻¹ • v) ∈ Set.Icc (0:ℝ) 1 := Guarded.radial_range _ _ _
  rw [cutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e.1]
  exact e.2

variable (hc : 0 < c) (ht : 0 < t)

include hc in
theorem gap : c^2 < (2*c)^2 := by nlinarith [sq_pos_of_pos hc]

include hc ht in
theorem plateau (h : square v ≤ (c*t)^2) : cutoff c t v = 1 := by
  have e : square (t⁻¹ • v) ≤ c^2 := by
    rw [square_scale,inv_pow,inv_mul_le_iff₀ (pow_pos ht 2),mul_comm]
    simpa only [mul_pow] using h
  have p : fixed c (2*c) (t⁻¹ • v) = 1 := Guarded.radial_one _ _ _ (gap hc) e
  rw [cutoff,p,Complex.ofReal_one]

include hc ht in
theorem outside (h : (2*c*t)^2 ≤ square v) : cutoff c t v = 0 := by
  have e : (2*c)^2 ≤ square (t⁻¹ • v) := by
    rw [square_scale,inv_pow,le_inv_mul_iff₀ (pow_pos ht 2),mul_comm]
    simpa only [mul_pow] using h
  have p : fixed c (2*c) (t⁻¹ • v) = 0 := Guarded.radial_zero _ _ _ (gap hc) e
  rw [cutoff,p,Complex.ofReal_zero]

include hc ht in
theorem inside (h : cutoff c t v ≠ 0) : ‖v‖ ≤ 2*c*t := by
  by_contra! e
  have k : |2*c| < ‖t⁻¹ • v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,abs_of_pos (by positivity : 0 < 2*c),
      lt_inv_mul_iff₀ ht,mul_comm]
    exact e
  apply h
  rw [cutoff,InteriorJets.fixed_zero (gap hc) k,Complex.ofReal_zero]

include hc ht in
theorem compact : HasCompactSupport (cutoff c t) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Fin 3 → ℝ) (2*c*t))
  intro v h
  exact by_contra fun e => h (by simpa using inside hc ht e)

include hc ht in
theorem nesting (wide : 2*c < d) (hv : v ∈ tsupport (cutoff c t)) :
    ∀ᶠ y in 𝓝 v, cutoff d t y = 1 := by
  have m : tsupport (cutoff c t) ⊆ {z | square z ≤ (2*c*t)^2} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le FrozenLog.smooth_square.continuous
      continuous_const)
    exact le_of_not_ge fun e => hz (outside hc ht e)
  have hd : 0 < d := by linarith
  have e : square v < (d*t)^2 := (m hv).trans_lt
    (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right wide ht) (by positivity) (by decide))
  filter_upwards [FrozenLog.smooth_square.continuous.continuousAt.eventually_lt
    continuousAt_const e] with z hz
  exact plateau hd ht hz.le

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.cutoff
#print axioms XuGap.ProtectedIntegral.smooth
#print axioms XuGap.ProtectedIntegral.unit
#print axioms XuGap.ProtectedIntegral.gap
#print axioms XuGap.ProtectedIntegral.plateau
#print axioms XuGap.ProtectedIntegral.outside
#print axioms XuGap.ProtectedIntegral.inside
#print axioms XuGap.ProtectedIntegral.compact
#print axioms XuGap.ProtectedIntegral.nesting
