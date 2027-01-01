import B7ActualOldOriginalAPTwoWordWick432

/-! Actual charge inverse is a signed on-site permutation. Hence the literal
positive-mass two-word normalized insertion inherits the same common interior
locality bound as the original massive overlap inverse. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2SpinReality
open LatticeGap Recon.Flux
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def chargeSign : Fin 4→ℂ:=![-1,1,1,-1]

theorem chargeSign_norm (i:Fin 4):‖chargeSign i‖=1:=by
  fin_cases i <;> norm_num [chargeSign]

theorem chargeSpin_signed (i j:Fin 4):
    chargeSpin i j=if j=partnerSpin i then chargeSign i else 0:=by
  rw [XuGap.ActualU2ChargeOrientation.chargeSpin_literal]
  fin_cases i <;> fin_cases j <;> norm_num [partnerSpin,chargeSign] <;> decide

theorem charge_signed (i j:Slot n):
    charge i j=if j=partnerSlot i then chargeSign i.2.1 else 0:=by
  classical
  simp only [charge,liftSpin,chargeSpin_signed,partnerSlot]
  by_cases h:j=(i.1,partnerSpin i.2.1,i.2.2)
  · subst j
    simp
  · have h2:¬(i.1=j.1 ∧ i.2.2=j.2.2 ∧ j.2.1=partnerSpin i.2.1):=by
      intro he
      apply h
      exact Prod.ext he.1.symm (Prod.ext he.2.2 he.2.1.symm)
    by_cases hh:i.1=j.1 ∧ i.2.2=j.2.2
    · have hn:¬j.2.1=partnerSpin i.2.1:=fun he=>h2 ⟨hh.1,hh.2,he⟩
      simp only [if_pos hh,if_neg hn,if_neg h]
    · simp only [if_neg hh,if_neg h]

theorem actual_charge_inv_transpose : (charge (n:=n))⁻¹=chargeᵀ:=by
  apply Matrix.inv_eq_left_inv
  have hh:star (charge (n:=n))=chargeᵀ:=by
    rw [←congrArg Matrix.transpose charge_real];rfl
  rw [←hh,actual_charge_unitary]

theorem actual_mul_charge_inv_entry (A:Op n)(i j:Slot n):
    (A*(charge:Op n)⁻¹) i j=chargeSign j.2.1*A i (partnerSlot j):=by
  classical
  rw [actual_charge_inv_transpose]
  simp [Matrix.mul_apply,charge_signed,mul_ite,mul_comm]

theorem actual_AP_local_majorana_inverse (U:Config n)(β m:ℝ)(R K:ℕ)(i j:Slot n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (h:SafeCone ((2*R)*K) i.1):
    ‖(majoranaMatrix U m)⁻¹ i j-(Magnetic.majorana U m)⁻¹ i j‖≤
      2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R):=by
  rw [majoranaMatrix,Magnetic.majorana,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      actual_mul_charge_inv_entry,actual_mul_charge_inv_entry,←mul_sub,norm_mul,chargeSign_norm,one_mul]
  exact actual_AP_local_massive_inverse U β m R K i (partnerSlot j) hA hP hm hm1 h

def basisField (i:Slot n):Slot n→ℂ:=fun j=>if j=i then 1 else 0

theorem actual_basis_dot (A:Op n)(i j:Slot n):
    basisField i⬝ᵥ(A*ᵥbasisField j)=A i j:=by
  classical
  simp [basisField,dotProduct,Matrix.mulVec,mul_ite,ite_mul]

theorem actual_AP_local_two_word (g0:Geometry)(β m:ℝ)(U:Config g0.n)(R K:ℕ)(i j:Slot g0.n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (h:SafeCone ((2*R)*K) i.1):
    ‖fieldWord U m 2 ![basisField j,basisField i]/vacuum U m-
      Magnetic.fieldWord U m 2 ![basisField j,basisField i]/Magnetic.berezin U m 1‖≤
      2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R):=by
  rw [actual_A_fieldWord_two_Wick g0 β m U hA hm hm1,actual_P_fieldWord_two_Wick g0 β m U hP hm hm1,
      actual_basis_dot,actual_basis_dot]
  exact actual_AP_local_majorana_inverse U β m R K i j hA hP hm hm1 h
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_majorana_inverse
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_two_word
