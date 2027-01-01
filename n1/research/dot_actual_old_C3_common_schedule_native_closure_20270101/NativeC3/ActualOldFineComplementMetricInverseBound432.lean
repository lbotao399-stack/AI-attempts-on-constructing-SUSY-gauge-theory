import ActualOldNativeTUniformOldHistory432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix
theorem actualOldFineComplementMetricInverseBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin))
    (i j:HistTwo):
    ‖(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹ i j‖≤
      (actualOldHistUniformMetricLower432 J κmin)⁻¹:=by
  exact actualOldHistUniformRegularInvEntryUpper432 J steps hA hJ κmin hmin hκ p hp i j
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementMetricInverseBound432
