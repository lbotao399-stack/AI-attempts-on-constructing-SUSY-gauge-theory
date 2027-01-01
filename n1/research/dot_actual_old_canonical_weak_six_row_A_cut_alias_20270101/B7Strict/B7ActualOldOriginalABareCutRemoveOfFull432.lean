import B7ActualOldOriginalAFieldWordCutGauge432
import B7ActualOldOriginalAGaugeDensityMove432
import B7ActualOldVacuumTwoCutFullIntegrableRemoval432

/-! Direct original A bare AP undivided cut removal. Original regulator
supplies full integrability; no independent fixed-cut price or hGauge.
Source-only actual target dependencies. -/
noncomputable section
namespace B7ActualOldOriginalA
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldVacuumTwoCut B7ActualOldPhysicalColorGauge
open scoped Matrix
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem actual_A_vacuum_cutMove (U:Config (2*P))(m:ℝ):
    vacuum (moved P hP U) m=vacuum U m:=by
  rw [←fieldWord_empty (moved P hP U) m,←fieldWord_empty U m]
  have h:=actual_A_fieldWord_cutMove P hP U m 0 (fun j=>Fin.elim0 j)
  have he:(fun j:Fin 0=>groupMatrix (2*P) 4 (cutGauge P hP U)*ᵥ (Fin.elim0 j))=
      (fun j:Fin 0=>Fin.elim0 j:Fin 0→Slot (2*P)→ℂ):=by
    funext j
    exact j.elim0
  rw [he] at h
  exact h

theorem actual_A_bare_cut_remove_of_full (β m:ℝ)
    (hFull:Integrable (fun U:Config (2*P)=>(gaugeDensity β U:ℂ)*vacuum U m) (linkMeasure (2*P))):
    denominator (n:=2*P) β m=
      ∫ R,(gaugeDensity β (cutFixedConfig P hP R):ℂ)*
        vacuum (cutFixedConfig P hP R) m ∂restMeasure P hP:=by
  unfold denominator
  apply actual_undivided_cut_remove_of_full P hP
  · intro U
    rw [actual_A_gaugeDensity_move P hP β U,actual_A_vacuum_cutMove P hP U m]
  · exact hFull


end B7ActualOldOriginalA
#print axioms B7ActualOldOriginalA.actual_A_bare_cut_remove_of_full
