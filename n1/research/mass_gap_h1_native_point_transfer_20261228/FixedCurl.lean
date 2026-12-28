import D4Bridge.FixedSpin

/-! One genuine transfer derivative supplies a factor of E s. Test
against the measured odd field with its actual nonzero normalization. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {o : H} {a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

theorem fixed_frequency (h : X ∈ fixedRadius H a b) :
    shellFrequency X ∈ fixedRadius H (a+1) (b+1) := by
  obtain ⟨K,hK,k⟩ := h
  refine ⟨K,hK,fun s hs hu => ?_⟩
  filter_upwards [low_energy,k s hs hu] with E he he'
  have hp := he.1
  change ‖((↑(s*E):ℂ) * Complex.I) • X E s‖ ≤ _
  rw [norm_smul ((↑(s*E):ℂ) * Complex.I) (X E s),norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (mul_pos hs hp),Real.rpow_add hp,Real.rpow_add hs,
    Real.rpow_one,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_left he' (mul_pos hs hp).le).trans
  apply le_of_eq
  ring

variable [CompleteSpace H] {T : ShellTranslations P o} {A : CompressedSpinor H} {v : ℂ}

theorem fixed_curl (hv : v ≠ 0)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → sharpGradient T A v w)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f) (u y z : WeylPair) :
    T.curl A χ u y z ∈ fixedRadius H (9/2) (7/2) := by
  have g := fixed_frequency (fixed_cancel hv hb h χ hc u y z)
  rw [show (7:ℝ)/2+1 = 9/2 by norm_num,show (5:ℝ)/2+1 = 7/2 by norm_num] at g
  exact g

omit [CompleteSpace H] in
theorem fixed_hook {V : Type} [AddCommGroup V] [Module ℂ V] {F : HookFrame V}
    {L : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {Q : Fin 2 → ℝ → H →L[ℂ] H} {c : ℂ}
    (f : HookOrbit F T L A Q c) (χ : CompactTransfer) (z : WeylPair)
    (h : T.curl A χ (spinUnit 0) (spinUnit 1) z ∈ fixedRadius H a b) :
    T.read χ.test (L (F.currentCurl z)) ∈ fixedRadius H a b := by
  apply fixed_eq ((fixedRadius H a b).smul_mem c⁻¹ h)
  intro E he hu s hs _
  have e : E ≤ 1 := by linarith
  simp only [Pi.smul_apply,f.curl_test χ he e hs z,inv_smul_smul₀ f.factor]

#print axioms XuGap.NativeSchwartz.fixed_frequency
#print axioms XuGap.NativeSchwartz.fixed_curl
#print axioms XuGap.NativeSchwartz.fixed_hook
end XuGap.NativeSchwartz
