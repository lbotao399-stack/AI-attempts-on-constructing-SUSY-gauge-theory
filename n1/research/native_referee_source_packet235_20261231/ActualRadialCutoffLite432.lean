import ActualRadialIntegralLite432
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual radial cutoff derivative weight χ'(r)/r³. Its total
physical E4 integral is exactly −2π². This is the radial factor
for the one-letter spinor residue and for the linear Taylor term
of the curvature residue. -/
namespace ActualRadialIntegralLite432
open MeasureTheory Set Filter Function
open scoped ContDiff
noncomputable section

def cutoffWeight (χ : ℝ→ℝ) (r : ℝ) : ℝ := deriv χ r/r^3

theorem cutoffWeight_mul (χ : ℝ→ℝ) {r : ℝ} (hr : 0<r) :
    r^3*cutoffWeight χ r=deriv χ r := by
  unfold cutoffWeight
  have h : r^3≠0 := pow_ne_zero _ hr.ne'
  field_simp

theorem cutoff_deriv_integrable (χ : ℝ→ℝ) (hχ : ContDiff ℝ 1 χ)
    {a b : ℝ} (hs : Function.support (deriv χ)⊆Ioc a b) : Integrable (deriv χ) := by
  have hc : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hcomp : HasCompactSupport (deriv χ) :=
    (isCompact_Icc : IsCompact (Icc a b)).of_isClosed_subset isClosed_closure
      (closure_minimal (hs.trans Ioc_subset_Icc_self) isClosed_Icc)
  exact hc.integrable_of_hasCompactSupport hcomp

theorem cutoff_radial_integrable (χ : ℝ→ℝ) (hχ : ContDiff ℝ 1 χ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support (deriv χ)⊆Ioc a b) :
    Integrable (fun x:E4=>cutoffWeight χ ‖x‖) := by
  rw [radial_integrable]
  apply (cutoff_deriv_integrable χ hχ hs).integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (cutoffWeight_mul χ hr).symm

theorem cutoff_radial_integral (χ : ℝ→ℝ) (hχ : ContDiff ℝ 1 χ)
    {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hs : Function.support (deriv χ)⊆Ioc a b) (h1 : χ a=1) (h0 : χ b=0) :
    (∫ x:E4,cutoffWeight χ ‖x‖)= -2*Real.pi^2 := by
  rw [radial_integral]
  have hI : (∫ r in Ioi (0:ℝ),r^3*cutoffWeight χ r)=∫ r in Ioi (0:ℝ),deriv χ r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact cutoffWeight_mul χ hr
  rw [hI]
  have hpos : Function.support (deriv χ)⊆Ioi (0:ℝ) :=
    hs.trans fun r hr =>ha.trans hr.1
  rw [←integral_indicator measurableSet_Ioi,indicator_eq_self.2 hpos,
    ←intervalIntegral.integral_eq_integral_of_support_subset hs]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _=>hχ.differentiable le_rfl x)
    ((cutoff_deriv_integrable χ hχ hs).intervalIntegrable)]
  rw [h1,h0]
  ring

end
end ActualRadialIntegralLite432

#print axioms ActualRadialIntegralLite432.cutoff_radial_integrable
#print axioms ActualRadialIntegralLite432.cutoff_radial_integral

namespace ActualRadialIntegralLite432
open MeasureTheory Set Filter Function
open scoped ContDiff
noncomputable section

/-- Concrete radial cutoff shape. Use smoothTransition directly,
not an unspecified chosen ContDiffBumpBase. It is 1 for r≤1
and 0 for r≥2. -/
def fluxChi (r : ℝ) : ℝ := Real.smoothTransition (2-r)

theorem fluxChi_smooth : ContDiff ℝ ∞ fluxChi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem fluxChi_one {r : ℝ} (h : r≤1) : fluxChi r=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem fluxChi_zero {r : ℝ} (h : 2≤r) : fluxChi r=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem fluxChi_deriv_support : Function.support (deriv fluxChi)⊆Ioc (1/2:ℝ) 3 := by
  intro r hr
  refine ⟨?_,?_⟩
  · by_contra hn
    have h : r<1 := by linarith
    have he : fluxChi =ᶠ[𝓝 r] fun _=>1 :=
      (lt_mem_nhds h).mono fun x hx=>fluxChi_one hx.le
    apply hr
    rw [he.deriv_eq,deriv_const]
  · by_contra hn
    have h : 2<r := by linarith
    have he : fluxChi =ᶠ[𝓝 r] fun _=>0 :=
      (gt_mem_nhds h).mono fun x hx=>fluxChi_zero hx.le
    apply hr
    rw [he.deriv_eq,deriv_const]

theorem concrete_cutoff_flux_total :
    (∫ x:E4,cutoffWeight fluxChi ‖x‖)= -2*Real.pi^2 :=
  cutoff_radial_integral fluxChi (fluxChi_smooth.of_le (by simp))
    (by norm_num) (by norm_num) fluxChi_deriv_support (fluxChi_one (by norm_num)) (fluxChi_zero (by norm_num))

end
end ActualRadialIntegralLite432

#print axioms ActualRadialIntegralLite432.concrete_cutoff_flux_total
