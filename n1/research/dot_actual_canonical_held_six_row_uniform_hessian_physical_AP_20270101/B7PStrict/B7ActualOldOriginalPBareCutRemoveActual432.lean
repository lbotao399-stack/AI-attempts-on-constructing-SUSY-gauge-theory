import B7ActualOldOriginalPFieldWordCutGauge432
import B7ActualOldVacuumTwoCutFullIntegrableRemoval432

/-! Actual original magnetic P bare-cut Haar theorem, keeping the original
magnetic density and periodic fermion seam. Use original Exchange and
PeriodicAlgebra continuity, not any vacuum positivity or endpoint callback. -/
noncomputable section
namespace B7ActualOldOriginalP
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldVacuumTwoCut B7ActualOldPhysicalColorGauge MeasureTheory
open LatticeDag.Exchange
open scoped Matrix
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem originalP_empty_fieldWord (U:Config (2*P))(m:ℝ):
    Magnetic.berezin U m 1=Magnetic.fieldWord U m 0 (fun j=>Fin.elim0 j):=by
  rw [magnetic_eq,←mon_nil,berezinOf_mon]
  unfold Magnetic.fieldWord
  congr 1
  funext j
  exact j.elim0

theorem originalP_actual_empty_cutMove (U:Config (2*P))(m:ℝ):
    Magnetic.berezin (movedSeam P hP Magnetic.omega U) m 1=Magnetic.berezin U m 1:=by
  rw [originalP_empty_fieldWord,originalP_empty_fieldWord]
  have h:=originalP_fieldWord_cutMove P hP U m 0 (fun j=>Fin.elim0 j)
  have he:(fun j:Fin 0=>groupMatrix (2*P) 4 (cutGaugeSeam P hP Magnetic.omega U)*ᵥ (Fin.elim0 j))=
      (fun j:Fin 0=>Fin.elim0 j:Fin 0→Slot (2*P)→ℂ):=by
    funext j
    exact j.elim0
  rw [he] at h
  exact h

theorem actual_original_P_bare_cut_remove_allMass (β m:ℝ):
    Magnetic.vacuum (2*P) β m=
      ∫R,(Magnetic.gaugeDensity β (cutFixedConfig P hP R):ℂ)*
        Magnetic.berezin (cutFixedConfig P hP R) m 1 ∂restMeasure P hP:=by
  unfold Magnetic.vacuum Magnetic.integral
  apply actual_magnetic_undivided_cut_remove_of_full P hP Magnetic.omega
  · intro U
    rw [originalMagneticGaugeDensity_moved P hP β U, originalP_actual_empty_cutMove P hP U m]
  · letI : IsFiniteMeasure (linkMeasure (2*P)) := by unfold linkMeasure; infer_instance
    exact (LatticeDag.Periodic.berezin_continuous β m 1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end B7ActualOldOriginalP
#print axioms B7ActualOldOriginalP.actual_original_P_bare_cut_remove_allMass
