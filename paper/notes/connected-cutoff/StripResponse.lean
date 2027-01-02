import StripFlow

/-! # Boundary correction as the integrated sum of single-site connected responses -/
namespace Paper.Reflection
open MeasureTheory Occupied
noncomputable section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)

def stripResponse (x : Lattice N) (t : ℝ) : ℂ :=
  tiltConnected (weightLaw (wilsonFamily N β hw)) stripEnergy
    (fun U => amplitude (opposite N) (fermionLinks U) (O U))
    (fun U => amplitude (opposite N) (fermionLinks U) 1) (stripSite x) t

include ht

theorem stripResponse_centered (x : Lattice N) (t a : ℝ) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) t
    let q := baseMoment (opposite N) μ O / baseMoment (opposite N) μ (fun _ => 1)
    stripResponse β hw O x t =
      (∫ U, ((stripSite x U - a : ℝ) : ℂ) *
        (amplitude (opposite N) (fermionLinks U) (O U) -
          q * amplitude (opposite N) (fermionLinks U) 1) ∂μ) /
        (massPartition (opposite N) μ 0 : ℂ) := by
  intro μ q
  let ν := weightLaw (wilsonFamily N β hw)
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hp := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  have hr := (stripPath_ae ν t _).mpr h
  have hv := amplitude_integrable (opposite N) h (tame_const 1)
  have hf := amplitude_integrable (opposite N) h ht
  have hc : Continuous (fun U => stripSite x U - a) := (stripSite_continuous x).sub continuous_const
  have ho := continuous_mul_integrable hc (amplitude_integrable (opposite N) hr ht)
  have h1 := continuous_mul_integrable hc (amplitude_integrable (opposite N) hr (tame_const 1))
  have hd : baseMoment (opposite N) μ (fun _ => 1) ≠ 0 := by
    rw [base_vacuum _ hr]
    exact Complex.ofReal_ne_zero.mpr (stripPath_positive ν h hp t).ne'
  rw [stripResponse,← tiltCentered_constant stripEnergy_continuous hf hv (stripSite_continuous x) a]
  unfold tiltConnected
  simp only [← stripPath_integral]
  have he (z u : ℂ) (b : ℝ) : (b:ℂ) * (z - q*u) = b • z - q*(b • u) := by
    rw [Complex.real_smul,Complex.real_smul]
    ring
  simp_rw [he]
  erw [integral_sub ho (h1.const_mul q), integral_const_mul]
  rw [← base_vacuum _ hr]
  have ratio (F V D E : ℂ) (hV : V ≠ 0) :
      (D * V - F * E)/V^2 = (D - (F/V) * E)/V := by
    field_simp
  exact ratio (baseMoment (opposite N) μ O) _ _ _ hd

private theorem stripCorrection_endpoints :
    let ν := weightLaw (wilsonFamily N β hw)
    let f := fun U => amplitude (opposite N) (fermionLinks U) (O U)
    let v := fun U => amplitude (opposite N) (fermionLinks U) 1
    stripCorrection β hw O =
      tiltedIntegral ν stripEnergy f 1 / tiltedIntegral ν stripEnergy v 1 -
        (∫ U, f U ∂ν) / (∫ U, v U ∂ν) := by
  intro ν f v
  rw [stripCorrection_eq β hw O ht,← stripPath_integral,← stripPath_integral,
      stripPath_one,weightLaw_expectation β hw]
  change _ = _ - baseMoment (opposite N) ν O / baseMoment (opposite N) ν (fun _ => 1)
  rw [base_vacuum _ (weightLaw_regular _)]
  rfl

theorem stripResponse_integral :
    stripCorrection β hw O = ∫ t in (0:ℝ)..1, ∑ x ∈ stripSites N, stripResponse β hw O x t := by
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hp := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  rw [stripCorrection_endpoints β hw O ht]
  exact (tiltConnected_integral stripEnergy_continuous
    (amplitude_integrable (opposite N) h ht) (amplitude_integrable (opposite N) h (tame_const 1))
    (stripPath_vacuum _ h hp) (stripSites N) stripSite stripSite_continuous (fun _ => rfl)).symm

theorem stripResponse_bound {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ‖stripResponse β hw O x t‖ ≤ B) :
    ‖stripCorrection β hw O‖ ≤
      4 * ((2 + ⌈3072 * Real.log (N.val:ℝ)^2⌉₊*2 : ℕ) : ℝ) * (N.val:ℝ)^3 * B := by
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hp := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  rw [stripCorrection_endpoints β hw O ht]
  refine (tiltConnected_bound stripEnergy_continuous
    (amplitude_integrable (opposite N) h ht) (amplitude_integrable (opposite N) h (tame_const 1))
    (stripPath_vacuum _ h hp) (stripSites N) stripSite stripSite_continuous (fun _ => rfl)
    hb).trans (mul_le_mul_of_nonneg_right ?_ hB)
  exact_mod_cast traceStrip_card N 3 _

end
end Paper.Reflection
