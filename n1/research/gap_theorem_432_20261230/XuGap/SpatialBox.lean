import XuGap.SpatialDilation

/-!
# A smooth spatial box with the physical translation phase

The three positive widths may differ. An inscribed rectangular
plateau and a circumscribed support box have fixed relative sizes.
-/

noncomputable section

open MeasureTheory Real

open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff

namespace XuGap

def spatialCut : ContDiffBump (0 : Spatial) :=
  ⟨2/(2*π),3/(2*π),by positivity,
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num)⟩

def spatialProfile : 𝓢(Spatial, ℂ) where
  toFun x := (spatialCut x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (spatialCut.contDiff (n := ⊤))
  decay' k n := by
    let f : Spatial → ℂ := fun x => spatialCut x
    have hs : ContDiff ℝ ∞ f :=
      Complex.ofRealCLM.contDiff.comp (spatialCut.contDiff (n := ⊤))
    have hc : HasCompactSupport f :=
      spatialCut.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
    have h : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    have hi : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow k).mul (hs.continuous_iteratedFDeriv hi).norm)
    exact ⟨C,fun x => le_trans (le_abs_self _) (hC x)⟩

def spatialKernel : 𝓢(Spatial, ℂ) := (FourierTransform.fourierCLE ℂ 𝓢(Spatial, ℂ)).symm spatialProfile

def spatialMultiplier (k : Spatial) : ℂ := (spatialCut ((-(2*π)⁻¹) • k) : ℂ)

theorem spatialKernel_phase (k : Spatial) :
    (∫ x, spatialKernel x * spatialPhase k x) = spatialMultiplier k := by
  have h : 𝓕 (⇑spatialKernel) ((-(2*π)⁻¹) • k) = spatialMultiplier k := by
    change (FourierTransform.fourierCLE ℂ 𝓢(Spatial, ℂ)) spatialKernel _ = _
    rw [spatialKernel, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [← h, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [spatialPhase, real_inner_smul_right, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul, mul_comm (spatialKernel x)]
  have he : 2 * π * -(-(2*π)⁻¹ * ⟪x,k⟫_ℝ) = ⟪x,k⟫_ℝ := by field_simp [Real.pi_ne_zero]
  rw [he]

variable {b : Fin 3 → ℝ}

def boxFrequency (b : Fin 3 → ℝ) (p k : Spatial) :=
  spatialDilation (fun i => (b i)⁻¹) (k - p)

theorem boxKernel_phase (hb : ∀ i, 0 < b i) (p k : Spatial) :
    (∫ x, boxKernel spatialKernel b p x * spatialPhase k x) =
      spatialMultiplier (boxFrequency b p k) := by
  let q := boxFrequency b p k
  have he (x : Spatial) : spatialPhase (-p) x * spatialPhase k x =
      spatialPhase q (spatialDilation b x) := by
    unfold spatialPhase q boxFrequency
    rw [spatialDilation_pairing hb, ← Complex.exp_add, inner_neg_right, inner_sub_right]
    push_cast
    congr 1
    ring
  have ht (x : Spatial) : boxKernel spatialKernel b p x * spatialPhase k x =
      (b 0 * b 1 * b 2) • (spatialKernel (spatialDilation b x) *
        spatialPhase q (spatialDilation b x)) := by
    rw [boxKernel, mul_assoc, mul_assoc (spatialKernel _), he, Complex.real_smul]
  simp_rw [ht, integral_smul]
  rw [spatialDilation_integral hb (f := fun x => spatialKernel x * spatialPhase q x)
      (spatialKernel.continuous.mul (spatialPhase_cont q)),
    smul_smul,mul_inv_cancel₀ (mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)).ne',
    one_smul, spatialKernel_phase]

theorem boxFrequency_plateau (hb : ∀ i, 0 < b i) {p k : Spatial}
    (h : ∀ i, |k i - p i| ≤ b i) :
    spatialMultiplier (boxFrequency b p k) = 1 := by
  have hi (i : Fin 3) : ‖boxFrequency b p k i‖ ≤ 1 := by
    rw [boxFrequency,spatialDilation_apply,norm_mul,norm_inv,Real.norm_of_nonneg (hb i).le]
    exact (inv_mul_le_iff₀ (hb i)).mpr (by simpa [Real.norm_eq_abs] using h i)
  have hn : ‖boxFrequency b p k‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
    refine ⟨by norm_num,?_⟩
    have hs (i : Fin 3) : ‖boxFrequency b p k i‖^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    linarith [hs 0,hs 1,hs 2]
  have hu : ‖(-(2*π)⁻¹) • boxFrequency b p k‖ ≤ 2/(2*π) := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹),
      div_eq_mul_inv, mul_comm]
    gcongr
  unfold spatialMultiplier
  rw [spatialCut.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu)]
  simp

end XuGap
