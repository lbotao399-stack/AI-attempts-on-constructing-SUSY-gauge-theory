import LocalBounds.SiteEstimates

/-!
Products of compact transfer tests become convolutions with the
normalization used in operatorTest. The uniform L¹ estimate below
will handle the fixed reciprocal root multiplier.
-/
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap FourierTransform
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5200

def Compose.invWave (x k : Momentum) : ℂ :=
  Complex.exp ((↑(2*π*⟪k,x⟫_ℝ) : ℂ) * Complex.I)

theorem Compose.inv_wave_norm (x k : Momentum) : ‖invWave x k‖ = 1 := by
  simp [invWave,Complex.norm_exp]

theorem Compose.inv_wave_sub (x y k : Momentum) :
    invWave (x-y) k = invWave (-y) k * invWave x k := by
  unfold invWave
  rw [inner_sub_right,inner_neg_right,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Compose.inverse_formula (f : CompactTransfer) (x : Momentum) :
    inverseKernel f.test x = ∫ k, invWave x k * f.f k := by
  simp only [inverseKernel,SchwartzMap.fourierTransformCLE_symm_apply,
    Real.fourierIntegralInv_eq']
  rfl

theorem Compose.forward_formula (f : CompactTransfer) (k : Momentum) :
    (∫ y, inverseKernel f.test y * invWave (-y) k) = f.f k := by
  have h : 𝓕 (⇑(inverseKernel f.test)) k = f.f k := by
    rw [← SchwartzMap.fourierTransformCLE_apply ℂ,inverseKernel,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [← h,Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,mul_comm (inverseKernel f.test y),invWave,inner_neg_right,real_inner_comm k y]
  rw [mul_neg,neg_mul,neg_mul]

theorem Compose.kernel_product (f g h : CompactTransfer) (eq : ∀ k, h.f k = f.f k * g.f k)
    (x : Momentum) : inverseKernel h.test x =
      ∫ y, inverseKernel f.test y * inverseKernel g.test (x-y) := by
  let Q (y k : Momentum) := inverseKernel f.test y * (invWave (x-y) k * g.f k)
  have cont : Continuous (Function.uncurry Q) := by
    have cg : Continuous g.f := g.smooth.continuous
    have cf : Continuous (inverseKernel f.test) := (inverseKernel f.test).continuous
    unfold Function.uncurry Q invWave
    fun_prop
  have hi : Integrable (Function.uncurry Q) (volume.prod volume) := by
    refine ((inverseKernel f.test).integrable.norm.mul_prod g.test.integrable.norm).mono'
      cont.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖inverseKernel f.test z.1 * (invWave (x-z.1) z.2 * g.f z.2)‖ ≤
      ‖inverseKernel f.test z.1‖ * ‖g.f z.2‖
    rw [norm_mul,norm_mul,inv_wave_norm,one_mul]
  have iy (y) : inverseKernel f.test y * inverseKernel g.test (x-y) = ∫ k, Q y k := by
    rw [inverse_formula g,← integral_const_mul]
  simp_rw [iy]
  rw [inverse_formula,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with k
  have factor (y) : Q y k = (inverseKernel f.test y * invWave (-y) k) *
      (invWave x k * g.f k) := by
    unfold Q
    rw [inv_wave_sub]
    ring
  simp_rw [factor]
  rw [integral_mul_const,forward_formula,eq]
  ring


def Compose.kernelNorm (f : CompactTransfer) : ℝ := ∫ x, ‖inverseKernel f.test x‖

theorem Compose.kernel_product_bound (f g h : CompactTransfer) (eq : ∀ k, h.f k = f.f k * g.f k) :
    kernelNorm h ≤ kernelNorm f * kernelNorm g := by
  let Q (y x : Momentum) := ‖inverseKernel f.test y‖ * ‖inverseKernel g.test (x-y)‖
  have norm (x y) : ‖Q y x‖ = Q y x := Real.norm_of_nonneg (by unfold Q; positivity)
  have each (y) : (∫ x, Q y x) = ‖inverseKernel f.test y‖ * kernelNorm g := by
    unfold Q kernelNorm
    rw [integral_const_mul]
    exact congrArg (fun a => ‖inverseKernel f.test y‖ * a)
      (integral_sub_right_eq_self (fun x => ‖inverseKernel g.test x‖) y)
  have cont : Continuous (Function.uncurry Q) := by
    unfold Function.uncurry Q
    fun_prop
  have hi : Integrable (Function.uncurry Q) (volume.prod volume) := by
    rw [integrable_prod_iff cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun y => ?_),?_⟩
    · have hx : Integrable (fun z => ‖inverseKernel g.test z‖) volume :=
        (inverseKernel g.test).integrable.norm
      exact (hx.comp_sub_right y).const_mul ‖inverseKernel f.test y‖
    · simp only [Function.uncurry_apply_pair,norm,each]
      exact (inverseKernel f.test).integrable.norm.mul_const _
  have bound (x) : ‖inverseKernel h.test x‖ ≤ ∫ y, Q y x := by
    rw [kernel_product f g h eq]
    apply (norm_integral_le_integral_norm _).trans_eq
    exact integral_congr_ae (Eventually.of_forall fun y => norm_mul _ _)
  refine (integral_mono (inverseKernel h.test).integrable.norm hi.integral_prod_right bound).trans_eq ?_
  change (∫ x, ∫ y, Q y x) = _
  rw [← integral_integral_swap hi]
  simp_rw [each]
  rw [integral_mul_const]
  rfl

theorem Compose.kernel_dilation (f : CompactTransfer) {r : ℝ} (hr : r ≠ 0) :
    kernelNorm (dilate f r hr) = kernelNorm f := by
  have hn : |(r ^ Module.finrank ℝ Momentum)⁻¹| ≠ 0 :=
    abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hr))
  apply smul_right_injective ℝ hn
  unfold kernelNorm
  dsimp only
  rw [← Measure.integral_comp_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [scaled_kernel,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul]

#print axioms XuGap.Compose.inv_wave_norm
#print axioms XuGap.Compose.inv_wave_sub
#print axioms XuGap.Compose.inverse_formula
#print axioms XuGap.Compose.forward_formula
#print axioms XuGap.Compose.kernel_product
#print axioms XuGap.Compose.kernel_product_bound
#print axioms XuGap.Compose.kernel_dilation
end XuGap
