import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
open scoped SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory
namespace OriginalQuarter
noncomputable section
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Test4 := 𝓢(E4, ℂ)

/-- Once the positive-time Laplace multiplier has its genuine Schwartz
extension, the actual typed test is the inverse Fourier transform. -/
def rtProfile (F : Test4) : Test4 := 𝓕⁻ F

theorem rtProfile_fourier (F : Test4) : 𝓕 (rtProfile F) = F :=
  FourierTransform.fourier_fourierInv_eq F

theorem rtProfile_zeroMean (F : Test4) (h : F 0=0) :
    ∫x:E4, rtProfile F x = 0 := by
  have b : ((𝓕 (rtProfile F) : Test4) : E4→ℂ) 0 = 0 := by
    rw [rtProfile_fourier, h]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at b
  simpa using b

def scaleRT (r : ℝ) (hr : r ≠ 0) (g : Test4) : Test4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ E4 r⁻¹ (inv_ne_zero hr)).toContinuousLinearEquiv) g

theorem scaleRT_apply (r : ℝ) (hr : r≠0) (g : Test4) (x : E4) :
    scaleRT r hr g x = g (r⁻¹ • x) := by rfl

theorem scaleRT_exact (r : ℝ) (hr : r≠0) (g : Test4) (x : E4) :
    scaleRT r hr g (r • x) = g x := by
  rw [scaleRT_apply, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem scaleRT_zeroMean (r : ℝ) (hr : r≠0) (g : Test4)
    (h : ∫x:E4,g x=0) : ∫x:E4,scaleRT r hr g x=0 := by
  simp only [scaleRT_apply]
  rw [Measure.integral_comp_smul]
  rw [h, smul_zero]

/-- Exact Fourier dilation on the literal four-dimensional Test space:
the Jacobian is r^4, not r^(-4). -/
theorem scaleRT_fourier (r : ℝ) (hr : 0<r) (g : Test4) (p : E4) :
    (𝓕 (scaleRT r hr.ne' g)) p = (r:ℂ)^4 * (𝓕 g) (r • p) := by
  change ((𝓕 (scaleRT r hr.ne' g) : Test4) : E4→ℂ) p =
    (r:ℂ)^4 * ((𝓕 g : Test4) : E4→ℂ) (r • p)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  let f : E4→ℂ := fun y=>Complex.exp ((↑(-2*Real.pi*⟪y,r • p⟫))*Complex.I) • g y
  have hi (x : E4) : ⟪r⁻¹ • x,r • p⟫ = ⟪x,p⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have H : (fun x : E4=>Complex.exp ((↑(-2*Real.pi*⟪x,p⟫))*Complex.I) • scaleRT r hr.ne' g x) =
      fun x=>f (r⁻¹ • x) := by
    funext x
    simp [f,hi,scaleRT_apply]
  rw [H,Measure.integral_comp_smul_of_nonneg volume f r⁻¹ (hR := inv_nonneg.mpr hr.le)]
  have hf : Module.finrank ℝ E4=4 := by simp [E4]
  rw [hf,inv_pow,inv_inv]
  simp [f,Complex.real_smul]

/-- Cutoff does not touch the physical positive-energy spectral support,
even after arbitrary positive dilation. -/
theorem physical_laplace_cutoff (χ : ℝ→ℂ) (hχ : ∀ e≥0,χ e=1)
    (F : E4→ℂ) (r : ℝ) (hr : 0<r) (p : E4) (hp : 0≤p 0) :
    (r:ℂ)^4 * χ ((r • p) 0) * F (r • p) = (r:ℂ)^4 * F (r • p) := by
  have h : 0 ≤ (r • p) 0 := mul_nonneg hr.le hp
  rw [hχ _ h,mul_one]

/-- Literal fixed-profile receiver. The analytic Laplace extension F is
supplied by the mathematical compact positive-time construction. No
scale-dependent approximation of g is made. -/
theorem exact_sector_profile (F : Test4) (L : E4→ℂ)
    (hF : ∀ p:E4,0≤p 0→F p=L p) (hz : L 0=0) :
    ∃ g : Test4, (∫x:E4,g x)=0 ∧
      ∀ r:ℝ,0<r→∃ h:Test4,(∀ x:E4,h (r • x)=g x) ∧
        (∫x:E4,h x)=0 ∧
        ∀p:E4,0≤p 0→(𝓕 h) p=(r:ℂ)^4 * L (r • p) := by
  have h0 : F 0=0 := by rw [hF 0 (by simp),hz]
  refine ⟨rtProfile F,rtProfile_zeroMean F h0,?_⟩
  intro r hr
  refine ⟨scaleRT r hr.ne' (rtProfile F),scaleRT_exact r hr.ne' _,
    scaleRT_zeroMean r hr.ne' _ (rtProfile_zeroMean F h0),?_⟩
  intro p hp
  rw [scaleRT_fourier r hr,rtProfile_fourier,hF (r • p) (mul_nonneg hr.le hp)]

/-- The old physical U=exp(i(tH−xP)) vacuum multiplier uses the positive
Fourier phase. Mathlib's forward Fourier has a negative phase; evaluating
it at −p (with p=(E,−P)/(2π)) is the actual physical convention. -/
theorem exact_sector_profile_positive (F : Test4) (L : E4→ℂ)
    (hF : ∀ p:E4,0≤p 0→F p=L p) (hz : L 0=0) :
    ∃ g : Test4, (∫x:E4,g x)=0 ∧
      ∀ r:ℝ,0<r→∃ h:Test4,(∀ x:E4,h (r • x)=g x) ∧
        (∫x:E4,h x)=0 ∧
        ∀p:E4,0≤p 0→(𝓕 h) (-p)=(r:ℂ)^4 * L (r • p) := by
  let Fn : Test4 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := E4)).toContinuousLinearEquiv F
  have h0 : Fn 0=0 := by
    change F (-0)=0
    rw [neg_zero,hF 0 (by simp),hz]
  refine ⟨rtProfile Fn,rtProfile_zeroMean Fn h0,?_⟩
  intro r hr
  refine ⟨scaleRT r hr.ne' (rtProfile Fn),scaleRT_exact r hr.ne' _,
    scaleRT_zeroMean r hr.ne' _ (rtProfile_zeroMean Fn h0),?_⟩
  intro p hp
  rw [scaleRT_fourier r hr,rtProfile_fourier]
  change (r:ℂ)^4 * F (-(r • (-p))) = _
  rw [smul_neg,neg_neg,hF (r • p) (mul_nonneg hr.le hp)]

#print axioms rtProfile_fourier
#print axioms rtProfile_zeroMean
#print axioms scaleRT_exact
#print axioms scaleRT_zeroMean
#print axioms physical_laplace_cutoff
#print axioms scaleRT_fourier
#print axioms exact_sector_profile
#print axioms exact_sector_profile_positive
end
end OriginalQuarter
