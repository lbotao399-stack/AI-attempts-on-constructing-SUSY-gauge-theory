import Coefficients

/-! Nonnegativity, reality, and strict positivity for unnormalized weighted
integrals. The strict witness may lie on the boundary of gauge support. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Transport MeasureTheory Filter Topology
namespace Actual1655.Spectral
variable {N : Side}

theorem weighted_re_nonneg (β : ℝ) (b : Site N → Axis → Axis → Bool) (f : Bkg N → ℂ)
    (hn : ∀ U ∈ tsupport (gaugeDensity β b), 0 ≤ (f U).re) :
    0 ≤ (fun U => (weighted β b f U).re) := by
  intro U
  change 0 ≤ (weighted β b f U).re
  by_cases hz : gaugeDensity β b U = 0
  · simp [weighted,hz]
  simpa [weighted] using mul_nonneg (show 0 ≤ gaugeDensity β b U from gauge_nonneg β b U)
    (hn U (subset_closure (Function.mem_support.mpr hz)))

theorem supported_nonneg (β : ℝ) (b : Site N → Axis → Axis → Bool) (f : Bkg N → ℂ)
    (hc : ContinuousOn f (tsupport (gaugeDensity β b)))
    (hn : ∀ U ∈ tsupport (gaugeDensity β b), 0 ≤ (f U).re) :
    0 ≤ (∫ V, weighted β b f V ∂linkHaar N).re := by
  change 0 ≤ RCLike.re (∫ V, weighted β b f V ∂linkHaar N)
  rw [← integral_re (weighted_integrable β b f hc)]
  exact integral_nonneg (weighted_re_nonneg β b f hn)

theorem supported_real (β : ℝ) (b : Site N → Axis → Axis → Bool) (f : Bkg N → ℂ)
    (hc : ContinuousOn f (tsupport (gaugeDensity β b)))
    (hi : ∀ U ∈ tsupport (gaugeDensity β b), (f U).im = 0) :
    (∫ V, weighted β b f V ∂linkHaar N).im = 0 := by
  have eq : (fun V => RCLike.im (weighted β b f V)) = fun _ => (0 : ℝ) := by
    funext V
    change (weighted β b f V).im = 0
    by_cases hz : gaugeDensity β b V = 0
    · simp [weighted,hz]
    simp [weighted,hi V (subset_closure (Function.mem_support.mpr hz))]
  change RCLike.im (∫ V, weighted β b f V ∂linkHaar N) = 0
  rw [← integral_im (weighted_integrable β b f hc),eq,integral_zero]

/-- A strictly positive real part at one support point suffices. This does
not require positive gauge density at that particular point. -/
theorem supported_positive (β : ℝ) (b : Site N → Axis → Axis → Bool) (f : Bkg N → ℂ)
    (hc : ContinuousOn f (tsupport (gaugeDensity β b)))
    (hn : ∀ U ∈ tsupport (gaugeDensity β b), 0 ≤ (f U).re)
    (U : Bkg N) (hu : U ∈ tsupport (gaugeDensity β b)) (hf : 0 < (f U).re) :
    0 < (∫ V, weighted β b f V ∂linkHaar N).re := by
  have ht : Tendsto (fun V => (f V).re) (𝓝[tsupport (gaugeDensity β b)] U) (𝓝 (f U).re) :=
    (Complex.continuous_re.comp_continuousOn hc) U hu
  have hp : {V | 0 < (f V).re} ∈ 𝓝[tsupport (gaugeDensity β b)] U :=
    ht (Ioi_mem_nhds hf)
  obtain ⟨O,ho,hou,sub⟩ := mem_nhdsWithin.mp hp
  have hm : 0 < linkHaar N (O ∩ Function.support (gaugeDensity β b)) := by
    unfold linkHaar
    exact (ho.inter (gaugeDensity_cont β b).isOpen_support).measure_pos _
      (mem_closure_iff.mp hu O ho hou)
  have hw := weighted_integrable β b f hc
  change 0 < RCLike.re (∫ V, weighted β b f V ∂linkHaar N)
  rw [← integral_re hw]
  apply (integral_pos_iff_support_of_nonneg (weighted_re_nonneg β b f hn) hw.re).mpr
  apply lt_of_lt_of_le hm (measure_mono _)
  intro V hV
  have hg : 0 < gaugeDensity β b V :=
    lt_of_le_of_ne (gauge_nonneg β b V) (Function.mem_support.mp hV.2).symm
  have hx : 0 < (f V).re := sub ⟨hV.1,subset_closure hV.2⟩
  apply Function.mem_support.mpr
  exact ne_of_gt (by simpa [weighted] using mul_pos hg hx)

#print axioms weighted_re_nonneg
#print axioms supported_nonneg
#print axioms supported_real
#print axioms supported_positive
end Actual1655.Spectral
