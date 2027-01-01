import B7ActualOldAPSingularContactProjection432
import B7FiniteChiralKernelProjectionZero432
import B7ActualOldAPContactIndexTwo432

/-! The true positive-chiral massless contact does not see an index−2
kernel, on either separate old original physical source. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix
variable {n:ℕ}[NeZero n]

theorem actual_A_contact_minus_index_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)(hi:((chir:Op g.n)*(1-overlap U)).trace= -2):
    berezin U 0 (oldPlusContact a x)=0:=by
  by_contra hn
  obtain ⟨h2,_⟩:=actual_A_contact_nonzero_index_two g β a U x h hn
  have hM:majoranaMatrix U 0=(charge:Op g.n)*overlap U:=by simp [majoranaMatrix,massive]
  have hstable:∀v:Slot g.n→ℂ,(majoranaMatrix U 0)*ᵥv=0→
      (majoranaMatrix U 0)*ᵥ((chir:Op g.n)*ᵥv)=0:=by
    rw [hM]
    exact actual_original_charge_kernel_stable _ (-polarity (wilsonH U)) (by simp [actual_polarity_square β U h]) (by simp [overlap])
  have hk:=original_chiral_kernel_split (majoranaMatrix U 0) hstable
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hidx:(Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) 1):ℤ)-
      (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) (-1)):ℤ)= -2:=by
    rw [actual_A_trace_index_kernel U β h] at hi
    exact_mod_cast hi
  have hp0:Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) 1)=0:=by omega
  have hs:¬IsUnit (overlap U):=fun hu=>hn (actual_A_contact_zero_unit g β a U x h hu)
  obtain ⟨P,_,hr,he⟩:=actual_A_singular_contact_projection g β a U h hs
  have hz:localPlusTrace P x=0:=by
    apply projection_localPlusTrace_zero_negative P _ x
    intro v hv
    rw [hr] at hv
    have hvM:(majoranaMatrix U 0)*ᵥv=0:=by
      rw [hM,←Matrix.mulVec_mulVec,show overlap U*ᵥv=0 from hv,Matrix.mulVec_zero]
    exact original_kernel_negative_of_positive_zero _ hstable hp0 v hvM
  exact hn (by rw [he x,hz,mul_zero])

theorem actual_P_contact_minus_index_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hi:((chir:Op g.n)*(1-Magnetic.overlap U)).trace= -2):
    Magnetic.berezin U 0 (oldPlusContact a x)=0:=by
  by_contra hn
  obtain ⟨h2,_⟩:=actual_P_contact_nonzero_index_two g β a U x h hn
  have hM:Magnetic.majorana U 0=(charge:Op g.n)*Magnetic.overlap U:=by simp [Magnetic.majorana,Magnetic.massive]
  have hstable:∀v:Slot g.n→ℂ,(Magnetic.majorana U 0)*ᵥv=0→
      (Magnetic.majorana U 0)*ᵥ((chir:Op g.n)*ᵥv)=0:=by
    rw [hM]
    exact actual_original_charge_kernel_stable _ (-polarity (Magnetic.wilsonH U)) (by simp [(fluxUnitary g.n β U h).2]) (by simp [Magnetic.overlap])
  have hk:=original_chiral_kernel_split (Magnetic.majorana U 0) hstable
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hidx:(Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) 1):ℤ)-
      (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) (-1)):ℤ)= -2:=by
    rw [actual_P_trace_index_kernel U β h] at hi
    exact_mod_cast hi
  have hp0:Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) 1)=0:=by omega
  have hs:¬IsUnit (Magnetic.overlap U):=fun hu=>hn (actual_P_contact_zero_unit g β a U x h hu)
  obtain ⟨P,_,hr,he⟩:=actual_P_singular_contact_projection g β a U h hs
  have hz:localPlusTrace P x=0:=by
    apply projection_localPlusTrace_zero_negative P _ x
    intro v hv
    rw [hr] at hv
    have hvM:(Magnetic.majorana U 0)*ᵥv=0:=by
      rw [hM,←Matrix.mulVec_mulVec,show Magnetic.overlap U*ᵥv=0 from hv,Matrix.mulVec_zero]
    exact original_kernel_negative_of_positive_zero _ hstable hp0 v hvM
  exact hn (by rw [he x,hz,mul_zero])

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_contact_minus_index_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_contact_minus_index_zero
