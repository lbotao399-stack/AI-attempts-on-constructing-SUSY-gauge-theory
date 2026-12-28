import XuGap.ActualFiniteBandUltralimitCompactSquare

noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem ccCplxRead_sub (f g : C_c(FourMomentum,ℂ)) :
    ccCplxRead U S e he (f-g) =
      ccCplxRead U S e he f - ccCplxRead U S e he g := by
  unfold ccCplxRead
  have h : ccCplxSymbol (f-g) = fun p => ccCplxSymbol f p - ccCplxSymbol g p := by
    funext p
    rfl
  rw [readBounded_congr U S e he (ccCplxSymbol_bounded _) ((ccCplxSymbol_bounded f).diff (ccCplxSymbol_bounded g)) h]
  exact readBounded_sub U S e he (ccCplxSymbol_bounded f) (ccCplxSymbol_bounded g)

theorem ccCplxRead_dist_square (x : Hilbert U S e he) (f g : C_c(FourMomentum,ℂ)) :
    ‖ccCplxRead U S e he f x-ccCplxRead U S e he g x‖^2 =
      ∫ p, ‖f p-g p‖^2 ∂actualLimitMeasure U S e he x := by
  rw [← ContinuousLinearMap.sub_apply,← ccCplxRead_sub U S e he]
  exact ccCplxRead_square U S e he x (f-g)

theorem actualLimitMeasure_finite (x : Hilbert U S e he) :
    IsFiniteMeasure (actualLimitMeasure U S e he x) :=
  ⟨(actualLimitMeasure_mass_le U S e he x).trans_lt ENNReal.ofReal_lt_top⟩


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.ccCplxRead_sub
#print axioms XuGap.ActualUltraPreHilbert.ccCplxRead_dist_square
#print axioms XuGap.ActualUltraPreHilbert.actualLimitMeasure_finite
end XuGap
