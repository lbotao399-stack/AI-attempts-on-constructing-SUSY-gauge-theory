import TargetReconstruction.ChargeDomain.Spectrum

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

open LineDeriv

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Space → H ≃ₗᵢ[ℂ] H}

/-- The smeared momentum uses the directional derivative of the smearing function. -/
def mom (h : Rep U) (f : Test) (μ : Fin 4) : alg U :=
  I • smear h (∂_{unit μ} f)

/-- Evaluation sends smeared momentum to multiplication by frequency. -/
theorem mom_eval (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ)
    {w : Space} (hw : ∀ g : Test, χ (smear h g) = 𝓕⁻ g w) (f : Test) (μ : Fin 4) :
    χ (mom h f μ) = (freq w μ : ℂ) * χ (smear h f) := by
  have ht : (inner ℝ · (unit μ)).HasTemperateGrowth := by fun_prop
  rw [mom, map_smul, hw, hw, SchwartzMap.fourierInv_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [unit, EuclideanSpace.inner_single_right, one_mul,
    smul_eq_mul, freq, ofReal_mul, ofReal_ofNat, Complex.real_smul]
  linear_combination (-(2 * Real.pi * w μ * 𝓕⁻ f w : ℂ)) * I_sq

/-- Along a translation orbit the line derivative is the translate of the generator. -/
theorem gen_line (h : Rep U) {ψ x : H} {b : Space} (hx : Gen U b ψ x) (a : Space) :
    HasLineDerivAt ℝ (fun t => U t ψ) (U a x) a b := by
  have hd := (((tr U a).restrictScalars ℝ).hasFDerivAt (x := U ((0 : ℝ) • b) ψ)).comp_hasDerivAt 0 hx
  exact hd.congr_of_eventuallyEq (.of_forall fun t => h.add_apply a (t • b) ψ)

/-- Integration by parts identifies smeared momentum on differentiable vectors. -/
theorem mom_apply (h : Rep U) (f : Test) {μ : Fin 4} {ψ x : H} (hx : Gen U (unit μ) ψ x) :
    (mom h f μ : H →L[ℂ] H) ψ = (smear h f : H →L[ℂ] H) (-I • x) := by
  have ht := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := ⇑f) (f' := ⇑(∂_{unit μ} f : Test)) (v := unit μ)
    (g := fun a => U a ψ) (g' := fun a => U a x) (B := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] H →L[ℝ] H))
    (integrable_orbit (μ := volume) h (show Integrable ⇑(∂_{unit μ} f : Test) from SchwartzMap.integrable _) continuous_id ψ)
    (integrable_orbit (μ := volume) h (show Integrable ⇑f from f.integrable) continuous_id x)
    (integrable_orbit (μ := volume) h (show Integrable ⇑f from f.integrable) continuous_id ψ)
    (fun a _ => f.differentiableAt.hasFDerivAt.hasLineDerivAt _)
    (fun a _ => gen_line h hx a)
  change (smear h f : H →L[ℂ] H) x = -(smear h (∂_{unit μ} f) : H →L[ℂ] H) ψ at ht
  rw [map_smul, ht, neg_smul, smul_neg, neg_neg]
  rfl

/-- A bump supported near the identity approximates a vector after normalization. -/
theorem bump_bound (h : Rep U) (ψ : H) {g : Space → ℝ} (hg : HasCompactSupport g)
    (hd : ContDiff ℝ ∞ g) (hn : 0 ≤ g) (ε : ℝ)
    (he : ∀ a ∈ tsupport g, ‖U a ψ - ψ‖ < ε) :
    ‖(smear h (bumpTest hg hd) : H →L[ℂ] H) ψ - (∫ a, g a) • ψ‖ ≤ (∫ a, g a) * ε := by
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hg
  have hi' := integrable_orbit h (show Integrable ⇑(bumpTest hg hd) from SchwartzMap.integrable _) continuous_id ψ
  change Integrable (fun a : Space => (g a : ℂ) • U a ψ) at hi'
  change ‖(∫ a : Space, (g a : ℂ) • U a ψ) - _‖ ≤ _
  rw [← integral_smul_const, ← integral_sub hi' (hi.smul_const ψ), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const ε) (.of_forall fun a => ?_)
  change ‖(g a : ℂ) • U a ψ - g a • ψ‖ ≤ _
  rw [Complex.coe_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (hn a)]
  by_cases ha : g a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (he _ (subset_tsupport g ha)).le (hn a)

/-- Testing against every smearing suffices for comparison of norms. -/
theorem of_smear (h : Rep U) {ψ φ : H}
    (hc : ∀ f, ‖(smear h f : H →L[ℂ] H) ψ‖ ≤ ‖(smear h f : H →L[ℂ] H) φ‖) :
    ‖ψ‖ ≤ ‖φ‖ := by
  by_contra! hn
  let ε := (‖ψ‖ - ‖φ‖) / 3
  have he : 0 < ε := by unfold ε; linarith
  have hb (x : H) : ∀ᶠ a in 𝓝 (0 : Space), ‖U a x - x‖ < ε := by
    apply ((h.cont x).sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds _)
    simpa [h.zero_apply] using he
  obtain ⟨g, hg, hs, hd, hr, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) ((hb ψ).and (hb φ))
  have hpos : 0 ≤ g := fun x => (hr ⟨x, rfl⟩).1
  have hI : 0 < ∫ a, g a := integral_pos_of_integrable_nonneg_nonzero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hs) hpos (by rw [h1]; norm_num : g 0 ≠ 0)
  have bound (x : H) (hx : ∀ a ∈ tsupport g, ‖U a x - x‖ < ε) := (abs_le.mp
    ((abs_norm_sub_norm_le _ _).trans (bump_bound h x hs hd hpos ε hx)))
  have hψ := (bound ψ fun a ha => (hg ha).1).1
  have hφ := (bound φ fun a ha => (hg ha).2).2
  rw [norm_smul, Real.norm_of_nonneg hI.le] at hψ hφ
  unfold ε at hψ hφ
  nlinarith [hc (bumpTest hs hd), mul_pos hI (sub_pos.mpr hn)]

end
end TargetReconstruction.Charge
