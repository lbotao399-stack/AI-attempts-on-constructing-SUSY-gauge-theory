import B7ActualOldOriginalChiralIndexConditional432

/-! Any nonzero undivided massless plus contact is concentrated at
actual two-mode index ±2 on each own admitted old source. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix
variable {n:ℕ}[NeZero n]

theorem actual_A_contact_nonzero_index_two (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)(hn:berezin U 0 (oldPlusContact a x)≠0):
    Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)=2 ∧
      (((chir:Op g.n)*(1-overlap U)).trace=2 ∨ ((chir:Op g.n)*(1-overlap U)).trace= -2):=by
  have hM:majoranaMatrix U 0=(charge:Op g.n)*overlap U:=by simp [majoranaMatrix,massive]
  have hk:=original_chiral_kernel_split (majoranaMatrix U 0)
    (by rw [hM];exact actual_original_charge_kernel_stable _ (-polarity (wilsonH U)) (by simp [actual_polarity_square β U h]) (by simp [overlap]))
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hp:=actual_A_massless_chiral_kernel_even U β 1 (by norm_num) h
  have hq:=actual_A_massless_chiral_kernel_even U β (-1) (by norm_num) h
  have h0:Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)≠0:=by
    intro hz
    have hu:IsUnit (overlap U):=Matrix.mulVec_injective_iff_isUnit.mp
      (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    exact hn (actual_A_contact_zero_unit g β a U x h hu)
  have h4:¬4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin):=fun hh=>
    hn (actual_A_four_kernel_contact_zero g β a U x h hh)
  obtain ⟨p,hp⟩:=hp;obtain ⟨q,hq⟩:=hq
  have h2:Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)=2:=by omega
  refine ⟨h2,?_⟩
  rw [actual_A_trace_index_kernel U β h]
  rcases (show p=1 ∧ q=0 ∨ p=0 ∧ q=1 by omega) with hh|hh
  · left;rw [hp,hq,hh.1,hh.2];norm_num
  · right;rw [hp,hq,hh.1,hh.2];norm_num

theorem actual_P_contact_nonzero_index_two (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hn:Magnetic.berezin U 0 (oldPlusContact a x)≠0):
    Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)=2 ∧
      (((chir:Op g.n)*(1-Magnetic.overlap U)).trace=2 ∨ ((chir:Op g.n)*(1-Magnetic.overlap U)).trace= -2):=by
  have hM:Magnetic.majorana U 0=(charge:Op g.n)*Magnetic.overlap U:=by simp [Magnetic.majorana,Magnetic.massive]
  have hk:=original_chiral_kernel_split (Magnetic.majorana U 0)
    (by rw [hM];exact actual_original_charge_kernel_stable _ (-polarity (Magnetic.wilsonH U)) (by simp [(fluxUnitary g.n β U h).2]) (by simp [Magnetic.overlap]))
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hp:=actual_P_massless_chiral_kernel_even U β 1 (by norm_num) h
  have hq:=actual_P_massless_chiral_kernel_even U β (-1) (by norm_num) h
  have h0:Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)≠0:=by
    intro hz
    have hu:IsUnit (Magnetic.overlap U):=Matrix.mulVec_injective_iff_isUnit.mp
      (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    exact hn (actual_P_contact_zero_unit g β a U x h hu)
  have h4:¬4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin):=fun hh=>
    hn (actual_P_four_kernel_contact_zero g β a U x h hh)
  obtain ⟨p,hp⟩:=hp;obtain ⟨q,hq⟩:=hq
  have h2:Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)=2:=by omega
  refine ⟨h2,?_⟩
  rw [actual_P_trace_index_kernel U β h]
  rcases (show p=1 ∧ q=0 ∨ p=0 ∧ q=1 by omega) with hh|hh
  · left;rw [hp,hq,hh.1,hh.2];norm_num
  · right;rw [hp,hq,hh.1,hh.2];norm_num

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_contact_nonzero_index_two
#print axioms B7ActualOldOriginalObsGauge.actual_P_contact_nonzero_index_two
