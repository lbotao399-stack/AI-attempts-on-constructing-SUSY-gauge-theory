import ChargeLimit.NegativeProfile
import ChargeLimit.EuclideanPair

/-! The Fourier-Laplace transform preserves the integral. The
unnormalized scaling convention is essential: the same test dilated
by r works at every scale, with no extra power or fitting constant. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered
variable {g : Test} {r s : ℝ}

lemma scale_support (hr : 0 < r) {x : X} (hx : x ∈ tsupport (dilate r g)) :
    r⁻¹ • x ∈ tsupport g := by
  rw [show ⇑(dilate r g) = (⇑g ∘ fun y => r⁻¹ • y) from funext (dilate_apply hr g)] at hx
  have hc : Continuous (fun y : X => r⁻¹ • y) := by fun_prop
  exact tsupport_comp_subset_preimage g hc hx

namespace Before
variable (h : Before g)
include h

def boundaryTest (h : Before g) : Test := 𝓕 h.profile

lemma integral_boundary : (∫ x, h.boundaryTest x) = ∫ x, g x := by
  rw [← inv_at_zero,boundaryTest,fourierInv_fourier_eq,h.profile_apply,coneFilter_zero]
  simp [phase_split]

lemma dilation (hr : 0 < r) : Before (dilate r g) := by
  refine ⟨dilate_compact hr h.compact,fun x hx => ?_⟩
  have he := h.time _ (scale_support hr hx)
  rw [PiLp.smul_apply,smul_eq_mul] at he
  exact neg_of_mul_neg_right he (inv_nonneg.mpr hr.le)

lemma ordered : PairOrder (reflect g) g := by
  refine ⟨reflect_compact h.compact,h.compact,fun x hx y hy => ?_⟩
  have he := h.time _ (reflect_support hx)
  rw [theta_time] at he
  exact (h.time _ hy).trans (neg_lt_zero.mp he)

lemma agreement (hs : 0 < s) (hr : 0 < r) {ξ : X} (hξ : weakFuture ξ) :
    ∀ᶠ p in 𝓝 ξ, integralWave hs (dilate_compact hr h.compact) p =
      cap (s • p) * 𝓕⁻ (dilate r h.boundaryTest) p := by
  have ht : Continuous (fun p : X => r • p) := by fun_prop
  filter_upwards [(ht.tendsto ξ).eventually (coneFilter_near (weak_closed_smul hξ hr.le))]
    with p hp
  change coneFilter (r • p) = 1 at hp
  rw [integralWave_apply,inv_dilate hr,boundaryTest,fourierInv_fourier_eq,h.profile_apply]
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : X => g x * (coneFilter (r • p) * Complex.exp (singlePhase x (r • p)))) hr.le
  rw [show Module.finrank ℝ X = 4 by simp [X],Complex.real_smul,Complex.ofReal_pow] at hi
  rw [← hi,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hp,one_mul,dilate_apply hr,← singlePhase_smul,smul_inv_smul₀ hr.ne']
  ring

end Before
end ChargeLimit.Tubes
