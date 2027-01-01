import XuGap.InteriorFrame
import XuGap.ShellDerivative

/-!
# Strict odd estimate at fixed boost weight
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {A : ℝ → Momentum → H →L[ℂ] H} {P : ℝ → H →L[ℂ] H}
    {Ω : H} {j s : ℝ}

/-- P selects timelike momenta below E. The adapted frame has a fixed
point vector at energy one, independent of the shrinking energy. -/
structure TimelikeOdd (P : ℝ → H →L[ℂ] H) (Ω : H) (j : ℝ)
    (A : ℝ → Momentum → H →L[ℂ] H) where
  frame : InteriorFrame H
  boost : ℝ → H ≃ₗᵢ[ℂ] H
  cov : ∀ E, 0 < E → E ≤ 1 → boost E (P E (A E 0 Ω)) =
    (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) • frame.T.P (boostedInterior E) frame.b
  U : Momentum → H ≃ₗᵢ[ℂ] H
  move : ∀ E, 0 < E → E ≤ 1 → ∀ x, P E (A E x Ω) = U x (P E (A E 0 Ω))

def vacuumRead (P : H →L[ℂ] H) (Ω : H) : (H →L[ℂ] H) →L[ℂ] H :=
  P.comp (ContinuousLinearMap.apply ℂ H Ω)

omit [CompleteSpace H] in
theorem vacuumRead_apply (P X : H →L[ℂ] H) (Ω : H) :
    vacuumRead P Ω X = P (X Ω) := rfl

theorem vacuumRead_shell {F : Momentum → H →L[ℂ] H} (a : RegularBand F)
    (P : H →L[ℂ] H) (Ω : H) (g : 𝓢(Momentum, ℂ)) (τ : ℝ) :
    P (shellRead g τ F Ω) = shellRead g τ (fun x => P (F x Ω)) := by
  rw [← vacuumRead_apply]
  unfold shellRead
  rw [← (vacuumRead P Ω).integral_comp_comm (a.integrable (inverseKernel g) τ)]
  simp only [map_smul,vacuumRead_apply]

theorem TimelikeOdd.point (a : TimelikeOdd P Ω j A) :
    Tendsto (fun E => ‖P E (A E 0 Ω)‖ / E^(j+1)) (𝓝[>] 0) (𝓝 0) := by
  refine a.frame.strict.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with E he he'
  change 0 < E at he
  rw [← (a.boost E).norm_map (P E _),a.cov E he (le_of_lt he'),boost_weight he,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ E^j),
    Real.rpow_add he,Real.rpow_one]
  field_simp

theorem TimelikeOdd.shell (a : TimelikeOdd P Ω j A) (ha : ∀ E, 0 < E → E ≤ 1 → RegularBand (A E))
    (g : 𝓢(Momentum, ℂ)) (τ : ℝ → ℝ) :
    Tendsto (fun E => ‖P E (shellRead g (τ E) (A E) Ω)‖ / E^(j+1)) (𝓝[>] 0) (𝓝 0) := by
  have h := a.point.const_mul (shellCost g)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E he
    change 0 < E at he
    positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with E he he'
  change 0 < E at he
  rw [vacuumRead_shell (ha E he (le_of_lt he')),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply shellRead_norm
  intro x
  rw [a.move E he (le_of_lt he'),LinearIsometryEquiv.norm_map]

end XuGap
