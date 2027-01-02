import ActualOldRetainedPairMassOriginZero432
import B7ActualOldAPContactIndexTwo432

/-! The actual original trace-index/kernel split and even quaternionic
ranks force the regular-or-four stratum when the actual trace is a
multiple of four. The true admitted index hypothesis remains named. -/
noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldRetainedSectorOfIndexNotTwo432 (U:Config n)(β:ℝ)
    (h:gaugeDensity β U≠0)
    (hidx:((chir:Op n)*(1-overlap U)).trace≠2 ∧
      ((chir:Op n)*(1-overlap U)).trace≠ -2):
    IsUnit (overlap U) ∨ 4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin):=by
  have hM:majoranaMatrix U 0=(charge:Op n)*overlap U:=by simp [majoranaMatrix,massive]
  have hk:=original_chiral_kernel_split (majoranaMatrix U 0)
    (by rw [hM];exact actual_original_charge_kernel_stable _ (-polarity (wilsonH U)) (by simp [actual_polarity_square β U h]) (by simp [overlap]))
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  obtain ⟨p,hp⟩:=actual_A_massless_chiral_kernel_even U β 1 (by norm_num) h
  obtain ⟨q,hq⟩:=actual_A_massless_chiral_kernel_even U β (-1) (by norm_num) h
  by_cases h0:Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)=0
  · exact Or.inl (Matrix.mulVec_injective_iff_isUnit.mp
      (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)))
  · right
    by_contra h4
    have h2:Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)=2:=by omega
    have hi:=actual_A_trace_index_kernel U β h
    rcases (show p=1 ∧ q=0 ∨ p=0 ∧ q=1 by omega) with hh|hh
    · apply hidx.1
      rw [hi,hp,hq,hh.1,hh.2]
      norm_num
    · apply hidx.2
      rw [hi,hp,hq,hh.1,hh.2]
      norm_num

theorem actualOldRetainedSectorOfIndexFour432 (U:Config n)(β:ℝ)
    (h:gaugeDensity β U≠0)
    (hidx:∃ j:ℤ,((chir:Op n)*(1-overlap U)).trace=((4*j:ℤ):ℂ)):
    IsUnit (overlap U) ∨ 4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin):=by
  obtain ⟨j,hj⟩:=hidx
  apply actualOldRetainedSectorOfIndexNotTwo432 U β h
  constructor
  · intro he
    have hi:(4*j:ℤ)=2:=by exact_mod_cast hj.symm.trans he
    omega
  · intro he
    have hi:(4*j:ℤ)= -2:=by exact_mod_cast hj.symm.trans he
    omega

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedSectorOfIndexNotTwo432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedSectorOfIndexFour432
