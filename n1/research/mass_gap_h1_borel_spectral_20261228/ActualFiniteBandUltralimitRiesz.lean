import XuGap.ActualFiniteBandUltralimitBoundedRead
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Scalar Radon measures of the actual finite-band limit, via the positive
continuous compactly supported symbol functional. This is not yet the
full Borel operator-valued calculus. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

theorem readBounded_add {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    (hfg : BoundedSymbol (fun p => f p + g p)) :
    readBounded U S e he (fun p => f p + g p) hfg =
      readBounded U S e he f hf + readBounded U S e he g hg := by
  have h := readBounded_sub U S e he hfg hg
  have h' : readBounded U S e he f hf =
      readBounded U S e he (fun p => f p + g p) hfg -
        readBounded U S e he g hg := by
    simpa only [add_sub_cancel_right] using h
  exact (sub_eq_iff_eq_add).mp h'.symm

theorem readBounded_congr {f g : FourMomentum → ℂ} (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    (h : f = g) : readBounded U S e he f hf = readBounded U S e he g hg := by
  subst g
  rfl

open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

def ccSymbol (f : C_c(FourMomentum, ℝ)) (p : FourMomentum) : ℂ := (f p : ℂ)

theorem ccSymbol_bounded (f : C_c(FourMomentum, ℝ)) : BoundedSymbol (ccSymbol f) := by
  have hc : Continuous (fun p => f p) := map_continuous f
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Complex.continuous_ofReal.measurable.comp hc.measurable,max C 0,fun p => ?_⟩
  change ‖(↑(f p) : ℂ)‖ ≤ max C 0
  rw [Complex.norm_real]
  by_cases h : p ∈ tsupport f
  · exact (hC p h).trans (le_max_left _ _)
  · have h0 : f p = 0 := by
      by_contra hn
      exact h (subset_closure hn)
    rw [h0,norm_zero]
    exact le_max_right _ _

def ccRead (f : C_c(FourMomentum, ℝ)) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  readBounded U S e he (ccSymbol f) (ccSymbol_bounded f)

def scalarFunctional (x : Hilbert U S e he) : C_c(FourMomentum, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪x,ccRead U S e he f x⟫_ℂ).re
  map_add' f g := by
    have h : ccSymbol (f+g) = fun p => ccSymbol f p + ccSymbol g p := by
      funext p
      simp [ccSymbol]
    unfold ccRead
    have hb : BoundedSymbol (fun p => ccSymbol f p + ccSymbol g p) := by
      rw [← h]
      exact ccSymbol_bounded _
    rw [readBounded_congr U S e he (ccSymbol_bounded _) hb h,
      readBounded_add U S e he (ccSymbol_bounded f) (ccSymbol_bounded g) hb]
    simp [ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' c f := by
    have h : ccSymbol (c • f) = fun p => (c:ℂ)*ccSymbol f p := by
      funext p
      simp [ccSymbol]
    unfold ccRead
    have hb : BoundedSymbol (fun p => (c:ℂ)*ccSymbol f p) := by
      rw [← h]
      exact ccSymbol_bounded _
    rw [readBounded_congr U S e he (ccSymbol_bounded _) hb h,
      readBounded_scale U S e he (ccSymbol_bounded f) _ hb]
    change (⟪x, (c:ℂ) • (readBounded U S e he (ccSymbol f) (ccSymbol_bounded f) x)⟫_ℂ).re =
      c * (⟪x,readBounded U S e he (ccSymbol f) (ccSymbol_bounded f) x⟫_ℂ).re
    rw [inner_smul_right]
    simp [Complex.mul_re]

theorem scalarFunctional_nonneg (x : Hilbert U S e he)
    (f : C_c(FourMomentum,ℝ)) (hf : 0 ≤ f) :
    0 ≤ scalarFunctional U S e he x f := by
  let g (p : FourMomentum) : ℂ := ↑(Real.sqrt (f p))
  have hg : BoundedSymbol g := by
    obtain ⟨_,C,hC⟩ := ccSymbol_bounded f
    refine ⟨Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (map_continuous f).measurable),
      Real.sqrt C,fun p => ?_⟩
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact (Real.le_norm_self _).trans (by simpa [ccSymbol] using hC p)
  have hs : (fun p => star (g p)) = g := by funext p; simp [g]
  let R := readBounded U S e he g hg
  have hsym (v w : Hilbert U S e he) : ⟪R v,w⟫_ℂ = ⟪v,R w⟫_ℂ := by
    have hsg : BoundedSymbol (fun p => star (g p)) := by rwa [hs]
    simpa only [hs,R] using readBounded_starLaw U S e he hg hsg v w
  have hprod : (fun p => g p*g p) = ccSymbol f := by
    funext p
    simp only [g,ccSymbol,← Complex.ofReal_mul,Real.mul_self_sqrt (hf p)]
  have hR : ccRead U S e he f = R*R := by
    unfold ccRead
    rw [readBounded_congr U S e he (ccSymbol_bounded f) (hg.product hg) hprod.symm]
    exact readBounded_product U S e he hg hg
  change 0 ≤ (⟪x,ccRead U S e he f x⟫_ℂ).re
  rw [hR,ContinuousLinearMap.mul_apply,← hsym x (R x)]
  exact inner_self_nonneg (𝕜 := ℂ) (x := R x)

def actualLimitMeasure (x : Hilbert U S e he) : Measure FourMomentum :=
  RealRMK.rieszMeasure (scalarFunctional_nonneg U S e he x)

theorem actualLimitMeasure_integral (x : Hilbert U S e he) (f : C_c(FourMomentum,ℝ)) :
    ∫ p, f p ∂actualLimitMeasure U S e he x = (⟪x,ccRead U S e he f x⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (scalarFunctional_nonneg U S e he x) f


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.readBounded_add
#print axioms XuGap.ActualUltraPreHilbert.readBounded_congr
#print axioms XuGap.ActualUltraPreHilbert.ccSymbol_bounded
#print axioms XuGap.ActualUltraPreHilbert.scalarFunctional_nonneg
#print axioms XuGap.ActualUltraPreHilbert.actualLimitMeasure_integral
end XuGap
