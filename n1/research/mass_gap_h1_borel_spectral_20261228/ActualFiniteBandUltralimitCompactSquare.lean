import XuGap.ActualFiniteBandUltralimitMeasureMass

noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

def ccCplxSymbol (f : C_c(FourMomentum, ℂ)) : FourMomentum → ℂ := f

theorem ccCplxSymbol_bounded (f : C_c(FourMomentum, ℂ)) : BoundedSymbol (ccCplxSymbol f) := by
  have hc : Continuous (fun p => f p) := map_continuous f
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable,max C 0,fun p => ?_⟩
  by_cases h : p ∈ tsupport f
  · exact (hC p h).trans (le_max_left _ _)
  · have h0 : f p = 0 := by
      by_contra hn
      exact h (subset_closure hn)
    change ‖f p‖ ≤ max C 0
    rw [h0,norm_zero]
    exact le_max_right _ _

def ccCplxRead (f : C_c(FourMomentum, ℂ)) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  readBounded U S e he (ccCplxSymbol f) (ccCplxSymbol_bounded f)

def ccNormSquare (f : C_c(FourMomentum, ℂ)) : C_c(FourMomentum, ℝ) where
  toContinuousMap := ⟨fun p => ‖f p‖^2,by fun_prop⟩
  hasCompactSupport' := by
    apply f.hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    apply subset_closure
    change ‖f p‖^2 ≠ 0 at hp
    exact fun h => hp (by simp [h])

theorem ccCplxRead_square (x : Hilbert U S e he) (f : C_c(FourMomentum, ℂ)) :
    ‖ccCplxRead U S e he f x‖^2 = ∫ p, ‖f p‖^2 ∂actualLimitMeasure U S e he x := by
  let F := ccCplxSymbol f
  have hF : BoundedSymbol F := ccCplxSymbol_bounded f
  have hs : BoundedSymbol (fun p => star (F p)) := by
    obtain ⟨hm,C,hC⟩ := hF
    exact ⟨Complex.continuous_conj.measurable.comp hm,C,fun p => by simpa using hC p⟩
  have hprod : (fun p => star (F p)*F p) = ccSymbol (ccNormSquare f) := by
    funext p
    change star (f p)*f p = (↑(‖f p‖^2):ℂ)
    simpa only [Complex.ofReal_pow] using Complex.conj_mul' (f p)
  have hread := readBounded_product U S e he hs hF
  rw [readBounded_congr U S e he (hs.product hF) (ccSymbol_bounded (ccNormSquare f)) hprod] at hread
  change ‖readBounded U S e he F hF x‖^2 = ∫ p, (ccNormSquare f) p ∂actualLimitMeasure U S e he x
  rw [actualLimitMeasure_integral,← inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hstar := readBounded_starLaw U S e he hF hs x (readBounded U S e he F hF x)
  rw [hstar]
  change _ = (⟪x,readBounded U S e he _ _ x⟫_ℂ).re
  rw [hread,ContinuousLinearMap.mul_apply]
  rfl


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.ccCplxSymbol_bounded
#print axioms XuGap.ActualUltraPreHilbert.ccCplxRead_square
end XuGap
