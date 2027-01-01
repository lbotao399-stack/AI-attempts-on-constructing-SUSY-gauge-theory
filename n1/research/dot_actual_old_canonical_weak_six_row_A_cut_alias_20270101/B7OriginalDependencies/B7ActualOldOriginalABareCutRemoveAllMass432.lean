import B7ActualOldOriginalABareCutRemoveOfFull432
import XuGap.ActualU1AdmittedPolarityU01
import XuGap.ActualU1SourceWellDefinedU01

/-! Actual original A bare-cut identity for every beta and mass.
The exact original donor weighted-word integrability and admitted slack
eliminate the last original full-integral premise. No new law. -/
noncomputable section
namespace B7ActualOldOriginalA
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open B7ActualOldVacuumTwoCut
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem actual_original_A_bare_cut_remove_allMass (β m:ℝ):
    denominator (n:=2*P) β m=
      ∫ R,(gaugeDensity β (cutFixedConfig P hP R):ℂ)*
        vacuum (cutFixedConfig P hP R) m ∂restMeasure P hP:=by
  apply actual_A_bare_cut_remove_of_full P hP
  simpa only [fieldWord_empty] using
    actual_weighted_word_integrable β m 0
      (fun (_:Config (2*P)) (j:Fin 0)=>Fin.elim0 j) continuous_const
      (fun U h=>actual_slack_admitted β U h)

end B7ActualOldOriginalA
#print axioms B7ActualOldOriginalA.actual_original_A_bare_cut_remove_allMass
