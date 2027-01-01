import B7ActualOldAPContactMinusIndexZero432
import B7ActualOldAPFourKernelSlopeZero432
import B7FiniteChiralKernelProjectionTrace432

/-! Actual original undivided sum of positive contacts: exactly the
first vacuum mass coefficient times plusScale² on index+2, zero
elsewhere. Higher kernels have zero first coefficient as well. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_A_contact_sum_index_two (g:Geometry)(β a:ℝ)(U:Config g.n)
    (h:gaugeDensity β U≠0)(hi:((chir:Op g.n)*(1-overlap U)).trace=2):
    (∑x:Site g.n,berezin U 0 (oldPlusContact a x))=oldMassVacSlope (overlap U)*(plusScale a)^2:=by
  have hM:majoranaMatrix U 0=(charge:Op g.n)*overlap U:=by simp [majoranaMatrix,massive]
  have hstable:∀v:Slot g.n→ℂ,(majoranaMatrix U 0)*ᵥv=0→
      (majoranaMatrix U 0)*ᵥ((chir:Op g.n)*ᵥv)=0:=by
    rw [hM]
    exact actual_original_charge_kernel_stable _ (-polarity (wilsonH U)) (by simp [actual_polarity_square β U h]) (by simp [overlap])
  have hk:=original_chiral_kernel_split (majoranaMatrix U 0) hstable
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hidx:(Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) 1):ℤ)-
      (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) (-1)):ℤ)=2:=by
    rw [actual_A_trace_index_kernel U β h] at hi
    exact_mod_cast hi
  by_cases h4:4≤Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)
  · have hz (x:Site g.n):berezin U 0 (oldPlusContact a x)=0:=
      actual_A_four_kernel_contact_zero g β a U x h h4
    simp [hz,actual_A_four_kernel_massSlope_zero g β U h h4]
  have h2:Module.finrank ℂ (LinearMap.ker (overlap U).mulVecLin)=2:=by omega
  have hq0:Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) (-1))=0:=by omega
  have hs:¬IsUnit (overlap U):=by
    intro hu
    have hh:LinearMap.ker (overlap U).mulVecLin=⊥:=
      LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [hh,finrank_bot] at h2
    omega
  obtain ⟨P,hP,hr,he⟩:=actual_A_singular_contact_projection g β a U h hs
  have ht:(∑x:Site g.n,localPlusTrace P x)=2:=by
    rw [projection_globalPlusTrace_rank_positive P hP (by
      intro v hv
      rw [hr] at hv
      have hvM:(majoranaMatrix U 0)*ᵥv=0:=by
        rw [hM,←Matrix.mulVec_mulVec,show overlap U*ᵥv=0 from hv,Matrix.mulVec_zero]
      exact original_kernel_positive_of_negative_zero _ hstable hq0 v hvM),hr,h2]
    norm_num
  simp_rw [he]
  rw [←Finset.mul_sum,ht]
  ring

theorem actual_P_contact_sum_index_two (g:Geometry)(β a:ℝ)(U:Config g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hi:((chir:Op g.n)*(1-Magnetic.overlap U)).trace=2):
    (∑x:Site g.n,Magnetic.berezin U 0 (oldPlusContact a x))=oldMassVacSlope (Magnetic.overlap U)*(plusScale a)^2:=by
  have hM:Magnetic.majorana U 0=(charge:Op g.n)*Magnetic.overlap U:=by simp [Magnetic.majorana,Magnetic.massive]
  have hstable:∀v:Slot g.n→ℂ,(Magnetic.majorana U 0)*ᵥv=0→
      (Magnetic.majorana U 0)*ᵥ((chir:Op g.n)*ᵥv)=0:=by
    rw [hM]
    exact actual_original_charge_kernel_stable _ (-polarity (Magnetic.wilsonH U)) (by simp [(fluxUnitary g.n β U h).2]) (by simp [Magnetic.overlap])
  have hk:=original_chiral_kernel_split (Magnetic.majorana U 0) hstable
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hidx:(Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) 1):ℤ)-
      (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) (-1)):ℤ)=2:=by
    rw [actual_P_trace_index_kernel U β h] at hi
    exact_mod_cast hi
  by_cases h4:4≤Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)
  · have hz (x:Site g.n):Magnetic.berezin U 0 (oldPlusContact a x)=0:=
      actual_P_four_kernel_contact_zero g β a U x h h4
    simp [hz,actual_P_four_kernel_massSlope_zero g β U h h4]
  have h2:Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin)=2:=by omega
  have hq0:Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) (-1))=0:=by omega
  have hs:¬IsUnit (Magnetic.overlap U):=by
    intro hu
    have hh:LinearMap.ker (Magnetic.overlap U).mulVecLin=⊥:=
      LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [hh,finrank_bot] at h2
    omega
  obtain ⟨P,hP,hr,he⟩:=actual_P_singular_contact_projection g β a U h hs
  have ht:(∑x:Site g.n,localPlusTrace P x)=2:=by
    rw [projection_globalPlusTrace_rank_positive P hP (by
      intro v hv
      rw [hr] at hv
      have hvM:(Magnetic.majorana U 0)*ᵥv=0:=by
        rw [hM,←Matrix.mulVec_mulVec,show Magnetic.overlap U*ᵥv=0 from hv,Matrix.mulVec_zero]
      exact original_kernel_positive_of_negative_zero _ hstable hq0 v hvM),hr,h2]
    norm_num
  simp_rw [he]
  rw [←Finset.mul_sum,ht]
  ring

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_contact_sum_index_two
#print axioms B7ActualOldOriginalObsGauge.actual_P_contact_sum_index_two
