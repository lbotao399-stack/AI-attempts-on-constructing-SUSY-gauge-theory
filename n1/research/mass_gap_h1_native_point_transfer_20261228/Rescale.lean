import LocalBounds.Cone
/-!
# The auxiliary input of radius two

The positive-band identification uses the native input cutoff 2.
For the density lemma this calls for halving the frequencies before
testing the unit-band cone. We dilate a test in position space and
leave Mathlib's Fourier convention unchanged.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

private def two : Momentum ≃L[ℝ] Momentum where
  toFun x := (2:ℝ) • x
  invFun x := (2:ℝ)⁻¹ • x
  left_inv x := inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0) x
  right_inv x := smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) x
  map_add' := smul_add _
  map_smul' c x := smul_comm _ c x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- Pull a test back by the map x ↦ 2x. -/
def squeeze : 𝓢(Momentum, ℂ) →L[ℂ] 𝓢(Momentum, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ two

theorem squeeze_apply (f : 𝓢(Momentum, ℂ)) (x : Momentum) :
    squeeze f x = f ((2:ℝ) • x) := rfl

theorem squeeze_onto : Function.Surjective squeeze := by
  intro f
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ two.symm f, ?_⟩
  ext x
  change f (two.symm (two x)) = _
  rw [two.symm_apply_apply]

theorem squeeze_short (η : ℝ) {f : 𝓢(Momentum, ℂ)}
    (hf : tsupport f ⊆ ball 0 (2*η)) : tsupport (squeeze f) ⊆ ball 0 η := by
  have hs : tsupport (squeeze f) ⊆ two ⁻¹' tsupport f :=
    closure_minimal (fun x hx => subset_closure (show two x ∈ Function.support f from hx))
      ((isClosed_tsupport _).preimage two.continuous)
  intro x hx
  have h : (2:ℝ) • x ∈ ball 0 (2*η) := hf (hs hx)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [mem_ball, dist_zero_right]
  linarith

/-- Frequencies in the original input band are halved in the hypothesis.
The outgoing momentum is unrestricted. -/
theorem local_approx {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {a : Momentum} (ha : ‖a‖ = 1) (T : 𝓢(Momentum, ℂ) →ₗ[ℂ] Y)
    (hT : Continuous T)
    (hnull : ∀ h : 𝓢(Momentum, ℂ), HasCompactSupport (𝓕 (⇑h)) →
      (∀ k : Momentum, ‖k - ⟪a,k⟫_ℝ • a‖ ≤ ⟪a,k⟫_ℝ + 2 →
        (-(2*Real.pi)⁻¹) • k ∉ tsupport (𝓕 (⇑h))) → T (squeeze h) = 0)
    (η : ℝ) (hη : 0 < η) (g : 𝓢(Momentum, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : 𝓢(Momentum, ℂ), tsupport f ⊆ ball 0 η ∧ ‖T g - T f‖ < ε := by
  have hd := D4.cone_density ha (2*η) (by positivity)
  obtain ⟨w,hw⟩ := squeeze_onto g
  obtain ⟨u, ⟨f,h,hf,⟨hc,ha'⟩,hu⟩,hb⟩ := hd.exists_mem_open
    (isOpen_ball (x := T g) (ε := ε) |>.preimage (hT.comp squeeze.continuous))
    ⟨w, show T (squeeze w) ∈ ball (T g) ε by rw [hw]; exact mem_ball_self hε⟩
  refine ⟨squeeze f,squeeze_short η hf,?_⟩
  change T (squeeze u) ∈ ball (T g) ε at hb
  rw [hu,map_add,map_add,hnull h hc ha',add_zero,mem_ball,dist_comm,dist_eq_norm] at hb
  exact hb

#print axioms XuGap.NativeSchwartz.squeeze
#print axioms XuGap.NativeSchwartz.squeeze_apply
#print axioms XuGap.NativeSchwartz.squeeze_onto
#print axioms XuGap.NativeSchwartz.squeeze_short
#print axioms XuGap.NativeSchwartz.local_approx

end XuGap.NativeSchwartz
