import B7ActualOldOriginalChiralKernelSplit432
import B7ActualOldOriginalTraceIndex432

/-! Exact old physical conditional index-to-contact zero implication.
The actual index parity is not supplied by another finite law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra XuGap.ActualU2VacuumSign
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_charge_mulVec_zero_iff (v:Slot n→ℂ):
    (charge:Op n)*ᵥv=0↔v=0:=by
  constructor
  · intro hv
    have hi:Function.Injective ((charge:Op n)*ᵥ·):=Matrix.mulVec_injective_iff_isUnit.mpr actual_charge_isUnit
    apply hi
    change (charge:Op n)*ᵥv=(charge:Op n)*ᵥ0
    rw [hv,Matrix.mulVec_zero]
  · rintro rfl;exact Matrix.mulVec_zero _

theorem actual_charge_kernel_eq (D:Op n):
    LinearMap.ker (((charge:Op n)*D):Op n).mulVecLin=LinearMap.ker D.mulVecLin:=by
  ext v
  change ((charge:Op n)*D)*ᵥv=0 ↔ D*ᵥv=0
  rw [←Matrix.mulVec_mulVec,actual_charge_mulVec_zero_iff]

theorem actual_original_charge_kernel_stable (D Q:Op n)(hQ:Q*Q=1)
    (hD:D=(1/2:ℂ) • (1-chir*Q)):
    ∀v:Slot n→ℂ,((charge:Op n)*D)*ᵥv=0→((charge:Op n)*D)*ᵥ((chir:Op n)*ᵥv)=0:=by
  intro v hv
  have he:Q*ᵥv=(chir:Op n)*ᵥv:=(actual_massless_Mzero_iff D Q hD v).mp hv
  apply (actual_massless_Mzero_iff D Q hD ((chir:Op n)*ᵥv)).mpr
  calc
    _=Q*ᵥ(Q*ᵥv):=congrArg (Q*ᵥ·) he.symm
    _=v:=by rw [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec]
    _=_:=by rw [Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec]

theorem actual_A_old_index_conditional_contact_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)
    (hindex:(4:ℤ) ∣ (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) 1):ℤ)-
      (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) (-1)):ℤ)):
    berezin U 0 (oldPlusContact a x)=0:=by
  have hM:majoranaMatrix U 0=(charge:Op g.n)*overlap U:=by simp [majoranaMatrix,massive]
  have hk:=original_chiral_kernel_split (majoranaMatrix U 0)
    (by rw [hM];exact actual_original_charge_kernel_stable _ (-polarity (wilsonH U)) (by simp [actual_polarity_square β U h]) (by simp [overlap]))
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hp:=actual_A_massless_chiral_kernel_even U β 1 (by norm_num) h
  have hq:=actual_A_massless_chiral_kernel_even U β (-1) (by norm_num) h
  rcases actual_kernel_zero_or_four_of_chiral_index _ _ _ hp hq hk hindex with hz|h4
  · have hu:IsUnit (overlap U):=by
      apply Matrix.mulVec_injective_iff_isUnit.mp
      apply (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    exact actual_A_contact_zero_unit g β a U x h hu
  · exact actual_A_four_kernel_contact_zero g β a U x h h4

theorem actual_P_old_index_conditional_contact_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)
    (hindex:(4:ℤ) ∣ (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) 1):ℤ)-
      (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) (-1)):ℤ)):
    Magnetic.berezin U 0 (oldPlusContact a x)=0:=by
  have hM:Magnetic.majorana U 0=(charge:Op g.n)*Magnetic.overlap U:=by simp [Magnetic.majorana,Magnetic.massive]
  have hk:=original_chiral_kernel_split (Magnetic.majorana U 0)
    (by rw [hM];exact actual_original_charge_kernel_stable _ (-polarity (Magnetic.wilsonH U)) (by simp [(fluxUnitary g.n β U h).2]) (by simp [Magnetic.overlap]))
  rw [hM,actual_charge_kernel_eq,←hM] at hk
  have hp:=actual_P_massless_chiral_kernel_even U β 1 (by norm_num) h
  have hq:=actual_P_massless_chiral_kernel_even U β (-1) (by norm_num) h
  rcases actual_kernel_zero_or_four_of_chiral_index _ _ _ hp hq hk hindex with hz|h4
  · have hu:IsUnit (Magnetic.overlap U):=by
      apply Matrix.mulVec_injective_iff_isUnit.mp
      apply (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    exact actual_P_contact_zero_unit g β a U x h hu
  · exact actual_P_four_kernel_contact_zero g β a U x h h4
theorem actual_A_old_trace_mod4_contact_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)(hi:∃k:ℤ,((chir:Op g.n)*(1-overlap U)).trace=4*k):
    berezin U 0 (oldPlusContact a x)=0:=by
  apply actual_A_old_index_conditional_contact_zero g β a U x h
  obtain ⟨k,hk⟩:=hi
  rw [actual_A_trace_index_kernel U β h] at hk
  refine ⟨k,?_⟩
  exact_mod_cast hk

theorem actual_P_old_trace_mod4_contact_zero (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hi:∃k:ℤ,((chir:Op g.n)*(1-Magnetic.overlap U)).trace=4*k):
    Magnetic.berezin U 0 (oldPlusContact a x)=0:=by
  apply actual_P_old_index_conditional_contact_zero g β a U x h
  obtain ⟨k,hk⟩:=hi
  rw [actual_P_trace_index_kernel U β h] at hk
  refine ⟨k,?_⟩
  exact_mod_cast hk
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_old_index_conditional_contact_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_old_index_conditional_contact_zero

#print axioms B7ActualOldOriginalObsGauge.actual_A_old_trace_mod4_contact_zero
#print axioms B7ActualOldOriginalObsGauge.actual_P_old_trace_mod4_contact_zero
