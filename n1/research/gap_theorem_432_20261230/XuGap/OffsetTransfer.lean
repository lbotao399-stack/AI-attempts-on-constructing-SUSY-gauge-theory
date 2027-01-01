import XuGap.TransferPatch

/-!
# A unit offset on transfer tests

Act on a smooth compact test by the translation phase. The shift
identity for inverse kernels then acts on arbitrary bounded continuous
translated matrix elements, including singular transfer spectra.
-/

open MeasureTheory Real

open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff ENat

noncomputable section

namespace XuGap

def offsetPhase (a k : Momentum) := Complex.exp ((⟪k,a⟫_ℝ : ℂ) * Complex.I)

theorem offsetPhase_smooth (a : Momentum) : ContDiff ℝ ∞ (offsetPhase a) := by
  have h : ContDiff ℝ ∞ (fun k : Momentum => ⟪k,a⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

structure CompactTransfer where
  f : Momentum → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

def CompactTransfer.test (g : CompactTransfer) := compactSchwartz g.smooth g.compact

def CompactTransfer.shift (g : CompactTransfer) (a : Momentum) : CompactTransfer where
  f k := offsetPhase a k * g.f k
  smooth := (offsetPhase_smooth a).mul g.smooth
  compact := g.compact.mul_left

theorem CompactTransfer.shift_kernel (g : CompactTransfer) (a x : Momentum) :
    inverseKernel (g.shift a).test x =
      inverseKernel g.test (x + (2*π)⁻¹ • a) := by
  simp only [inverseKernel, FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with k
  change Complex.exp _ • (offsetPhase a k * g.f k) = Complex.exp _ • g.f k
  rw [offsetPhase, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    inner_add_right, real_inner_smul_right]
  have h : 2 * π * (⟪k,x⟫_ℝ + (2*π)⁻¹ * ⟪k,a⟫_ℝ) = 2 * π * ⟪k,x⟫_ℝ + ⟪k,a⟫_ℝ := by
    field_simp [Real.pi_ne_zero]
  rw [h, Complex.ofReal_add, add_mul]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def offsetRead (A : Momentum → H) (a : Momentum) (g : CompactTransfer) : H :=
  ∫ x, inverseKernel g.test x • A ((-(2*π)) • x + a)

theorem offsetRead_shift (A : Momentum → H) (a : Momentum) (g : CompactTransfer) :
    offsetRead A a g = offsetRead A 0 (g.shift a) := by
  unfold offsetRead
  rw [← integral_add_right_eq_self (fun x : Momentum =>
    inverseKernel g.test x • A ((-(2*π)) • x + a)) ((2*π)⁻¹ • a)]
  apply integral_congr_ae
  filter_upwards with x
  rw [g.shift_kernel, smul_add, smul_smul, neg_mul, mul_inv_cancel₀ (by positivity),
    neg_one_smul, add_assoc, neg_add_cancel]

theorem offsetRead_integrable (g : CompactTransfer) (A : Momentum → H) (a : Momentum)
    (ha : Continuous A) {M : ℝ} (hb : ∀ x, ‖A x‖ ≤ M) :
    Integrable (fun x => inverseKernel g.test x • A ((-(2*π)) • x + a)) :=
  smear_integrable volume (inverseKernel g.test)
    (ha.comp ((continuous_const_smul _).add continuous_const)) (fun _ => hb _)

end XuGap
