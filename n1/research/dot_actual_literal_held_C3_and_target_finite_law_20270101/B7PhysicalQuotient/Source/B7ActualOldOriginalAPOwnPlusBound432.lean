import B7ActualOldOriginalAPLocalPlusWick432

/-! Each original positive-mass normalized chiral bilinear has the
actual finite coefficient budget divided by m on its own support. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign Recon.Flux
open LatticeGap LatticeDag.Exchange
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_majorana_inverse_entry_bound (D:Op n)(m:ℝ)
    (hD:‖D⁻¹‖≤1/m)(i j:Slot n):‖((charge:Op n)*D)⁻¹ i j‖≤1/m:=by
  rw [Matrix.mul_inv_rev,actual_mul_charge_inv_entry,norm_mul,chargeSign_norm,one_mul]
  exact (entry_norm_le_l2 _ _ _).trans hD

theorem actual_A_twoWord_bound (g0:Geometry)(β m:ℝ)(U:Config g0.n)(i j:Slot g0.n)
    (hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ‖fieldWord U m 2 ![basisField j,basisField i]/vacuum U m‖≤1/m:=by
  rw [actual_A_fieldWord_two_Wick g0 β m U hA hm hm1,actual_basis_dot,majoranaMatrix]
  exact actual_majorana_inverse_entry_bound _ m (actual_A_massive_inverse β m U hA hm hm1).2 i j

theorem actual_P_twoWord_bound (g0:Geometry)(β m:ℝ)(U:Config g0.n)(i j:Slot g0.n)
    (hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ‖Magnetic.fieldWord U m 2 ![basisField j,basisField i]/Magnetic.berezin U m 1‖≤1/m:=by
  rw [actual_P_fieldWord_two_Wick g0 β m U hP hm hm1,actual_basis_dot,Magnetic.majorana]
  exact actual_majorana_inverse_entry_bound _ m (actual_P_massive_inverse β m U hP hm hm1).2 i j

theorem plus_coeff_sum_bound (F:Fin 4→Fin 4→Fin 3→ℂ)(a B:ℝ)(h:∀i j k,‖F i j k‖≤B):
    ‖((1/2:ℂ)*(plusScale a)^2)*∑i:Fin 4,∑j:Fin 4,plusCoeff i j * ∑k:Fin 3,F i j k‖≤
    ‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*B:=by
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold plusCoeffBudget
  simp only [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul]
  simp only [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  exact h i j k

theorem actual_A_plus_site_bound (g0:Geometry)(β m a:ℝ)(U:Config g0.n)(x:Site g0.n)
    (hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ‖berezin U m (plusSite a x)/vacuum U m‖≤
      ‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(1/m):=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_A_berezin_two_basis,mul_div_assoc,Finset.sum_div]
  exact plus_coeff_sum_bound _ a _ (fun i j k=>actual_A_twoWord_bound g0 β m U (x,j,k) (x,i,k) hA hm hm1)

theorem actual_P_plus_site_bound (g0:Geometry)(β m a:ℝ)(U:Config g0.n)(x:Site g0.n)
    (hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    ‖Magnetic.berezin U m (plusSite a x)/Magnetic.berezin U m 1‖≤
      ‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*(1/m):=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_P_berezin_two_basis,mul_div_assoc,Finset.sum_div]
  exact plus_coeff_sum_bound _ a _ (fun i j k=>actual_P_twoWord_bound g0 β m U (x,j,k) (x,i,k) hP hm hm1)
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_plus_site_bound
#print axioms B7ActualOldOriginalObsGauge.actual_P_plus_site_bound
