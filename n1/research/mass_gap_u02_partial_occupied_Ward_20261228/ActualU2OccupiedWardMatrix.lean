import XuGap.ActualU2QuaternionicProjection
import Mathlib.Tactic.NoncommRing
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2OccupiedWardMatrix
noncomputable section
open scoped Matrix
open ActualFiniteSU2OverlapU01 ActualU2SectorProjection ActualU2QuaternionicProjection
open ActualU2SpinReality ActualU2GWAlgebra ActualU2JDet ActualU2VacuumSign
variable {n:ℕ} [NeZero n]
theorem chirMinus_eq_compl : (chirMinus:Op n)=1-chirPlus := by
  unfold chirPlus chirMinus
  module
theorem chirPlus_right : (chirPlus:Op n)*chir=chirPlus := by
  unfold chirPlus
  simp only [smul_mul_assoc,add_mul,one_mul,actual_chir_sq]
  module
theorem chirMinus_right : (chirMinus:Op n)*chir= -chirMinus := by
  unfold chirMinus
  simp only [smul_mul_assoc,sub_mul,one_mul,actual_chir_sq]
  module
theorem chirMinus_selfadjoint : star (chirMinus:Op n)=chirMinus := by
  rw [chirMinus_eq_compl,star_sub,star_one,chirPlus_selfadjoint]
theorem occupation_chir_complement (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    chir*overlap U=occupied U*chirPlus-(1-occupied U)*chirMinus := by
  have hD := actual_overlap_star β U h
  have h1 : star (overlap U)*chir=chir*overlap U := by
    rw [hD,mul_assoc,actual_chir_sq,mul_one]
  rw [←h1,literal_occupied_overlap U,star_add,star_mul,star_mul,chirPlus_selfadjoint,chirMinus_selfadjoint,
    occupied_selfadjoint β U h,star_sub,star_one,occupied_selfadjoint β U h,add_mul,mul_assoc,mul_assoc,
    chirPlus_right,chirMinus_right,mul_neg]
  abel
theorem occupied_bar_intertwine (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    (occupied U).map star * J=J*occupied U := by
  have hh:=actual_occupied_quaternionic β U h
  have h2:=congrArg (fun A:Op n=>A.map (starRingEnd ℂ)) hh
  simp only [Matrix.map_mul] at h2
  change (occupied U).map star * (J.map star)=(J.map star)*(((occupied U).map star).map star) at h2
  have he:((occupied U).map star).map star=occupied U := by ext i j; exact star_star _
  rw [J_real,he] at h2
  exact h2
theorem actual_A_projection_identities (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    ((occupied U).map star)*(charge*overlap U)= -J*occupied U*chirPlus ∧
      (-(1-occupied U))*J*(charge*overlap U)=(1-occupied U)*chirMinus := by
  let P:=occupied U
  let Q:=1-P
  let A:=charge*overlap U
  have hP:P*P=P:=occupied_projector β U h
  have hPQ:P*Q=0 := by dsimp [Q]; rw [mul_sub,mul_one,hP,sub_self]
  have hQP:Q*P=0 := by dsimp [Q]; rw [sub_mul,one_mul,hP,sub_self]
  have hQ:Q*Q=Q := by change (1-P)*(1-P)=1-P; rw [mul_sub,sub_mul,mul_one,mul_one,hQP,sub_zero]
  have hA : A= -J*(P*chirPlus-Q*chirMinus) := by
    unfold A
    rw [charge_eq,mul_assoc,occupation_chir_complement β U h]
  have hPJ : P.map star*J=J*P:=occupied_bar_intertwine β U h
  have hPX : P*(P*chirPlus-Q*chirMinus)=P*chirPlus := by
    rw [mul_sub,←mul_assoc P P,hP,←mul_assoc P Q,hPQ,zero_mul,sub_zero]
  have hQX : Q*(P*chirPlus-Q*chirMinus)= -(Q*chirMinus) := by
    rw [mul_sub,←mul_assoc Q P,hQP,zero_mul,←mul_assoc Q Q,hQ,zero_sub]
  constructor
  · change P.map star*A= -J*P*chirPlus
    rw [hA]
    calc
      _ = -(P.map star*J)*(P*chirPlus-Q*chirMinus) := by simp [mul_assoc]
      _ = -(J*P)*(P*chirPlus-Q*chirMinus) := by rw [hPJ]
      _ = -J*(P*(P*chirPlus-Q*chirMinus)) := by simp [mul_assoc]
      _ = _ := by rw [hPX,mul_assoc]
  · change (-Q)*J*A=Q*chirMinus
    rw [hA]
    calc
      _ = Q*(J*J)*(P*chirPlus-Q*chirMinus) := by simp [mul_assoc]
      _ = -(Q*(P*chirPlus-Q*chirMinus)) := by rw [J_square,mul_neg,mul_one,neg_mul]
      _ = _ := by rw [hQX,neg_neg]
#print axioms chirMinus_eq_compl
#print axioms chirPlus_right
#print axioms chirMinus_right
#print axioms chirMinus_selfadjoint
#print axioms occupation_chir_complement
#print axioms occupied_bar_intertwine
#print axioms actual_A_projection_identities
end
end XuGap.ActualU2OccupiedWardMatrix
