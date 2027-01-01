import B7ActualOldOriginalAPMasslessPhysicalLaw432

/-! The two original own-support physical kernel entries are bounded by 1
uniformly in finite geometry, all β, and m∈[0,1]. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open XuGap.ActualU2SpinReality XuGap.ActualU2VacuumSign XuGap.ActualU2GaugeMass
open XuGap.ActualU2GWAlgebra XuGap.ActualU1MatrixSpectralU01 Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_charge_unitary : star (charge (n:=n))*charge=1:=by
  have hh:star (charge (n:=n))= -charge:=by
    rw [←charge_transpose,←congrArg Matrix.transpose charge_real];rfl
  have hJ : J*chir*(J*chir)=-(1:Op n):=by
    calc
      _=J*(chir*J)*chir:=by simp only [mul_assoc]
      _=J*(J*chir)*chir:=by rw [chir_J_commute]
      _=(J*J)*(chir*chir):=by simp only [mul_assoc]
      _=-1:=by rw [J_square,actual_chir_sq,mul_one]
  rw [hh,charge_eq]
  simp only [neg_mul,mul_neg,neg_neg,hJ]

theorem actual_overlap_convex_norm (V:Op n)(hV:‖V‖=1):‖(1/2:ℂ) • (1+V)‖≤1:=by
  rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have h:=norm_add_le (1:Op n) V
  rw [norm_one,hV] at h
  linarith

theorem actual_A_overlap_norm_le_one (β:ℝ)(U:Config n)(h:gaugeDensity β U≠0):‖overlap U‖≤1:=
  actual_overlap_convex_norm _ (unitary_norm _ (overlap_unitary_factor β U h))

theorem actual_P_overlap_norm_le_one (β:ℝ)(U:Config n)(h:Magnetic.gaugeDensity β U≠0):‖Magnetic.overlap U‖≤1:=by
  have hV:star (chir*polarity (Magnetic.wilsonH U))*(chir*polarity (Magnetic.wilsonH U))=1:=by
    rw [star_mul,(fluxUnitary n β U h).1,actual_chir_star,mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,(fluxUnitary n β U h).2]
  exact actual_overlap_convex_norm _ (unitary_norm _ hV)

theorem actual_massive_convex_norm (D:Op n)(hD:‖D‖≤1)(m:ℝ)(hm:0≤m)(hm1:m≤1):
    ‖(m:ℂ) • (1:Op n)+((1-m:ℝ):ℂ) • D‖≤1:=by
  calc
    _≤‖(m:ℂ) • (1:Op n)‖+‖((1-m:ℝ):ℂ) • D‖:=norm_add_le _ _
    _=m+(1-m)*‖D‖:=by rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,abs_of_nonneg (sub_nonneg.mpr hm1),norm_one,mul_one]
    _≤m+(1-m)*1:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hm1))
    _=1:=by ring

theorem actual_A_majorana_entry_le_one (β m:ℝ)(U:Config n)(i j:Slot n)(h:gaugeDensity β U≠0)(hm:0≤m)(hm1:m≤1):
    ‖majoranaMatrix U m i j‖≤1:=by
  refine (entry_norm_le_l2 _ i j).trans ?_
  unfold majoranaMatrix
  refine (norm_mul_le _ _).trans ?_
  rw [unitary_norm _ actual_charge_unitary,one_mul]
  exact actual_massive_convex_norm _ (actual_A_overlap_norm_le_one β U h) m hm hm1

theorem actual_P_majorana_entry_le_one (β m:ℝ)(U:Config n)(i j:Slot n)(h:Magnetic.gaugeDensity β U≠0)(hm:0≤m)(hm1:m≤1):
    ‖Magnetic.majorana U m i j‖≤1:=by
  refine (entry_norm_le_l2 _ i j).trans ?_
  unfold Magnetic.majorana
  refine (norm_mul_le _ _).trans ?_
  rw [unitary_norm _ actual_charge_unitary,one_mul]
  exact actual_massive_convex_norm _ (actual_P_overlap_norm_le_one β U h) m hm hm1
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_charge_unitary
#print axioms B7ActualOldOriginalObsGauge.actual_A_majorana_entry_le_one
#print axioms B7ActualOldOriginalObsGauge.actual_P_majorana_entry_le_one
