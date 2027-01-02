import ActualOldNativeRawComparisonThreshold432
import ActualOldNativeDelayedFixedBandScale432
/-! Exact original common weak ball radius/magnitude in logarithmic coupling
coordinate. This is the actual native FinalCap, including the extra radius
cell needed for the signed stored predecessor. Fixed L/J/K before periods. -/
namespace Step17Source.Occupied.Marked
open Filter Topology Step17Source.Occupied.HardTwo
noncomputable section

theorem actualOldNativeDelayedWeakRadiusScale432
    (step:ActualOrdinaryHistoryStep)(K:ℕ)(D:ℝ→ℕ)(Cr:ℝ)(hCr:0≤Cr)
    (hD:∀ᶠ v in atTop,(D v:ℝ)≤Cr*v^2):
    ∃C:ℝ,0≤C∧∀ᶠ v in atTop,
      0≤actualOldNativeOriginalWeakComparisonFinalCap432 step (D v+1) K
        (Real.exp (-(49:ℝ)/100*v))∧
      actualOldNativeOriginalWeakComparisonFinalCap432 step (D v+1) K
        (Real.exp (-(49:ℝ)/100*v))≤C*(1+v^2)*Real.exp (-(49:ℝ)/100*v):=by
  obtain ⟨C0,hC0,hcap⟩:=actualOldNativeOriginalWeakComparisonLinearRadius432 step K
  refine ⟨C0*(Cr+2),by positivity,?_⟩
  filter_upwards [hD] with v hv
  constructor
  · unfold actualOldNativeOriginalWeakComparisonFinalCap432
      actualOldNativeOriginalWeakComparisonDelta432 actualOldNativeOriginalWeakComparisonQCap432
      actualOldNativeRawFineComparisonChordCap432
    positivity
  · calc
      _≤C0*(((D v+1:ℕ):ℝ)+1)*Real.exp (-(49:ℝ)/100*v):=
        hcap (D v+1) _ (Real.exp_nonneg _)
      _≤C0*(Cr*v^2+2)*Real.exp (-(49:ℝ)/100*v):=by
        have hR:(((D v+1:ℕ):ℝ)+1)≤Cr*v^2+2:=by push_cast;linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hC0) (Real.exp_nonneg _)
      _≤_:=by
        have hq:Cr*v^2+2≤(Cr+2)*(1+v^2):=by nlinarith [sq_nonneg v]
        calc
          _≤C0*((Cr+2)*(1+v^2))*Real.exp (-(49:ℝ)/100*v):=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hC0) (Real.exp_nonneg _)
          _=_:=by ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedWeakRadiusScale432
