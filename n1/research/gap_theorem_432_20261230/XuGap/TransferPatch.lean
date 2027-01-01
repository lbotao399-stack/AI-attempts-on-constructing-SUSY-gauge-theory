import XuGap.SchwartzBlock
import XuGap.TransferKernel

/-!
# The norm cost of transfer cutoffs, derivatives and division on a patch

The inverse Fourier kernel stays in its original coordinates. The
adjoint linear rescaling acts on the translation argument. Thus the
estimate remains valid even if the linear map is singular.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped InnerProductSpace SchwartzMap FourierTransform ENat ContDiff

namespace XuGap

def inverseKernel (g : 𝓢(Momentum, ℂ)) : 𝓢(Momentum, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(Momentum, ℂ)).symm g

def translateBy (L : Momentum →L[ℝ] Momentum) (x : Momentum) : Momentum :=
  (-(2*π)) • (ContinuousLinearMap.adjoint L) x

theorem rescaled_phase (g : 𝓢(Momentum, ℂ)) (L : Momentum →L[ℝ] Momentum) (k : Momentum) :
    (∫ x, inverseKernel g x * Complex.exp
      ((↑⟪translateBy L x,k⟫_ℝ : ℂ) * Complex.I)) = g (L k) := by
  have h : 𝓕 (⇑(inverseKernel g)) (L k) = g (L k) := by
    change (FourierTransform.fourierCLE ℂ 𝓢(Momentum, ℂ)) (inverseKernel g) _ = _
    rw [inverseKernel, ContinuousLinearEquiv.apply_symm_apply]
  rw [← h, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [translateBy,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,mul_comm (inverseKernel g x)]
  congr 2
  push_cast
  ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem patch_reciprocal {χ : Momentum → ℂ} (hs : ContDiff ℝ ∞ χ)
    (h : Momentum →L[ℝ] ℝ) (hn : ∀ k ∈ tsupport χ, h k ≠ 0) :
    ContDiff ℝ ∞ (fun k => χ k * (h k : ℂ)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k ∈ tsupport χ
  · have hh : ContDiff ℝ ∞ (fun k => (h k : ℂ)) := Complex.ofRealCLM.contDiff.comp h.contDiff
    exact hs.contDiffAt.mul (hh.contDiffAt.inv (by
      change (↑(h k) : ℂ) ≠ 0
      exact_mod_cast hn k hk))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hk] with x hx
    have hz : χ x = 0 := Classical.byContradiction fun hne =>
      hx (subset_closure (s := Function.support χ) hne)
    rw [hz,zero_mul]

end XuGap
