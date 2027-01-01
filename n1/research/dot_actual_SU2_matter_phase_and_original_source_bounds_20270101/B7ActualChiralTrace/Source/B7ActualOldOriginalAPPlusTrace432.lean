import B7ActualOldOriginalAPOwnPlusBound432

/-! The literal original plusSite normalized Wick value is exactly the
positive-chirality local diagonal trace of the original massive overlap
inverse, not independent color or observer data. -/
noncomputable section
set_option maxHeartbeats 100000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def localPlusTrace (A:Op n)(x:Site n):ℂ:=∑b:Fin 3,(A (x,0,b) (x,0,b)+A (x,1,b) (x,1,b))

theorem plusProjection_literal :
    (1/2:ℂ) • (1+gradingSpin)=Matrix.diagonal (![1,1,0,0]:Fin 4→ℂ):=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gradingSpin,Matrix.one_apply,Matrix.diagonal_apply]

theorem plusCoeff_literal (i j:Fin 4):
    plusCoeff i j=(!![(0:ℂ),-1,0,0;1,0,0,0;0,0,0,0;0,0,0,0]) i j:=by
  unfold plusCoeff
  rw [plusProjection_literal,Matrix.mul_diagonal,XuGap.ActualU2ChargeOrientation.chargeSpin_literal]
  fin_cases i <;> fin_cases j <;> norm_num

theorem plusCoeff_cases (i j:Fin 4):
    plusCoeff i j=if i=0 ∧ j=1 then -1 else if i=1 ∧ j=0 then 1 else 0:=by
  rw [plusCoeff_literal]
  fin_cases i <;> fin_cases j <;> norm_num

theorem actual_plus_inverse_trace (D:Op n)(x:Site n):
    (∑i:Fin 4,∑j:Fin 4,plusCoeff i j*
      ∑b:Fin 3,((charge:Op n)*D)⁻¹ (x,j,b) (x,i,b))=
      localPlusTrace D⁻¹ x:=by
  let F:=fun i j:Fin 4=>plusCoeff i j*∑b:Fin 3,((charge:Op n)*D)⁻¹ (x,j,b) (x,i,b)
  have h0:(∑j:Fin 4,F 0 j)=∑b:Fin 3,D⁻¹ (x,1,b) (x,1,b):=by
    rw [Finset.sum_eq_single (1:Fin 4)]
    · unfold F
      rw [plusCoeff_cases]
      simp only [true_and,if_true,Matrix.mul_inv_rev,actual_mul_charge_inv_entry,partnerSlot,partnerSpin,chargeSign,
        Matrix.cons_val_zero,one_mul,neg_mul,Finset.sum_neg_distrib,neg_neg]
    · intro j hj hj1
      unfold F
      rw [plusCoeff_cases]
      simp [hj1]
    · simp
  have h1:(∑j:Fin 4,F 1 j)=∑b:Fin 3,D⁻¹ (x,0,b) (x,0,b):=by
    rw [Finset.sum_eq_single (0:Fin 4)]
    · unfold F
      rw [plusCoeff_cases]
      simp [Matrix.mul_inv_rev,actual_mul_charge_inv_entry,partnerSlot,partnerSpin,chargeSign]
    · intro j hj hj0
      unfold F
      rw [plusCoeff_cases]
      simp [hj0]
    · simp
  have h2:(∑j:Fin 4,F 2 j)=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    unfold F
    rw [plusCoeff_cases]
    simp
  have h3:(∑j:Fin 4,F 3 j)=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    unfold F
    rw [plusCoeff_cases]
    simp
  change (∑i:Fin 4,∑j:Fin 4,F i j)=localPlusTrace D⁻¹ x
  rw [Fin.sum_univ_four,h0,h1,h2,h3]
  simp [localPlusTrace,Finset.sum_add_distrib,add_comm]

theorem actual_A_plus_site_trace (g:Geometry)(β m a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    berezin U m (plusSite a x)/vacuum U m=((1/2:ℂ)*(plusScale a)^2)*localPlusTrace (massive U m)⁻¹ x:=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_A_berezin_two_basis,mul_div_assoc,Finset.sum_div,
    actual_A_fieldWord_two_Wick g β m U h hm hm1,actual_basis_dot,majoranaMatrix]
  rw [actual_plus_inverse_trace]

theorem actual_P_plus_site_trace (g:Geometry)(β m a:ℝ)(U:Config g.n)(x:Site g.n)
    (h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    Magnetic.berezin U m (plusSite a x)/Magnetic.berezin U m 1=((1/2:ℂ)*(plusScale a)^2)*localPlusTrace (Magnetic.massive U m)⁻¹ x:=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_P_berezin_two_basis,mul_div_assoc,Finset.sum_div,
    actual_P_fieldWord_two_Wick g β m U h hm hm1,actual_basis_dot,Magnetic.majorana]
  rw [actual_plus_inverse_trace]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_plus_site_trace
#print axioms B7ActualOldOriginalObsGauge.actual_P_plus_site_trace
