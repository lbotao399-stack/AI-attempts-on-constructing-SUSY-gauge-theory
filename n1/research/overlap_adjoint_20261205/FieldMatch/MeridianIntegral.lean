import EquatorMean

/-! # Weak meridian transport to the spatial edge -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


variable {f f' g g' : ℝ → ℂ} {h : ℝ}

/-- Testing a transport equation with the affine function vanishing
at h. There is no derivative assumption at s=0 or s=h. -/
def meridian_test (h : ℝ) (f g : ℝ → ℂ) (s : ℝ) : ℂ :=
  f s + (s-h:ℝ) * g s

def meridian_mean (h : ℝ) (f g : ℝ → ℂ) : ℂ :=
  (h:ℂ)⁻¹ * ∫ s in (0:ℝ)..h, meridian_test h f g s

theorem meridian_integrable (u : IntervalIntegrable f volume 0 h)
    (v : IntervalIntegrable g volume 0 h) :
    IntervalIntegrable (meridian_test h f g) volume 0 h :=
  u.add (v.continuousOn_mul (show ContinuousOn (fun s : ℝ => ((s-h:ℝ):ℂ)) _ by
    fun_prop))

theorem meridian_identity (a : 0 < h) (u : ContinuousOn f (Icc 0 h))
    (v : IntervalIntegrable g volume 0 h)
    (d : ∀ s ∈ Ioo 0 h, HasDerivAt f (g s) s) :
    meridian_mean h f g = f 0 := by
  let k := fun s : ℝ => ((s-h:ℝ):ℂ) * f s
  have kc : ContinuousOn k (Icc 0 h) := by
    exact (show ContinuousOn (fun s : ℝ => ((s-h:ℝ):ℂ)) _ by fun_prop).mul u
  have kd : ∀ s ∈ Ioo 0 h, HasDerivAt k (meridian_test h f g s) s := by
    intro s hs
    have m := ((hasDerivAt_id' s).sub_const h).ofReal_comp.mul (d s hs)
    simpa only [Complex.ofReal_one,one_mul] using m
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a.le kc kd
    (meridian_integrable (u.intervalIntegrable_of_Icc a.le) v)
  unfold meridian_mean
  rw [eq]
  simp only [k,sub_self,zero_sub,Complex.ofReal_neg,Complex.ofReal_zero,zero_mul,
    neg_mul,neg_neg]
  exact inv_mul_cancel_left₀ (by exact_mod_cast a.ne') _

theorem meridian_difference (a : 0 < h) (b : h ≤ 1)
    (p₁ : IntervalIntegrable f volume 0 h) (p₂ : IntervalIntegrable g volume 0 h)
    (p₃ : IntervalIntegrable f' volume 0 h) (p₄ : IntervalIntegrable g' volume 0 h) :
    ‖meridian_mean h f g - meridian_mean h f' g'‖ ≤
    h⁻¹ * ∫ s in (0:ℝ)..h, (‖f s - f' s‖ + ‖g s - g' s‖) := by
  have h₁ := meridian_integrable p₁ p₂
  have h₂ := meridian_integrable p₃ p₄
  unfold meridian_mean
  rw [← mul_sub,← intervalIntegral.integral_sub h₁ h₂,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr a.le)
  refine (intervalIntegral.norm_integral_le_integral_norm a.le).trans ?_
  apply intervalIntegral.integral_mono_on a.le (h₁.sub h₂).norm
    ((p₁.sub p₃).norm.add (p₂.sub p₄).norm)
  intro s hs
  have hc : ‖((s-h:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith [hs.1]
  simp only [meridian_test,Pi.sub_apply]
  rw [add_sub_add_comm,← mul_sub]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc))

#print axioms XuGap.EnergyUnits.meridian_integrable
#print axioms XuGap.EnergyUnits.meridian_identity
#print axioms XuGap.EnergyUnits.meridian_difference

end EnergyUnits
end XuGap
