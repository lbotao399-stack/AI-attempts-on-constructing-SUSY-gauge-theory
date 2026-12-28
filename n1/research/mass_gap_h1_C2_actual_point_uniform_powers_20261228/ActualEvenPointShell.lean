import XuGap.ActualPointBandVariation
import XuGap.MovingDerivative
import XuGap.EvenBoost
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) (i:ι) (hi:X.fields.parity i=false)
 {E:ℝ} (he:0<E)
theorem actualRealCut_zero_square :
    let Q:=X.fields.susy.cutQ X.energy he.le 0
    let V:=X.fields.susy.cutBar X.energy he.le 0
    X.fields.susy.scaledRealCut 0 X.energy he (by norm_num:0<(1:ℝ))*
      X.fields.susy.scaledRealCut 0 X.energy he (by norm_num:0<(1:ℝ))=Q*V+V*Q:=by
  dsimp only
  apply ContinuousLinearMap.ext
  intro v
  rw [X.fields.susy.realCut_square,X.fields.susy.cut_mixed]
  simp [Superalgebra.spinP]
theorem actualMoving_null_zero (Y:H→L[ℂ] H) (x:Momentum):
    HasLineDerivAt ℝ (S.moving Y E 1)
      (translationAction ((1/2:ℂ) • (X.fields.susy.cutQ X.energy he.le 0*
        X.fields.susy.cutBar X.energy he.le 0+X.fields.susy.cutBar X.energy he.le 0*
        X.fields.susy.cutQ X.energy he.le 0)) (S.moving Y E 1 x)) x (nullChart 0):=by
  have h:= (X.moving_null Y he (by norm_num:0<(1:ℝ)) 0 x).smul (1/2:ℝ)
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,actualRealCut_zero_square X he] at h
  have hEq (P A:H→L[ℂ] H):translationAction ((1/2:ℂ) • P) A=(1/2:ℝ) • translationAction P A:=by
    rw [translationAction,translationAction,LinearMap.smul_apply,LinearMap.smul_apply,gradedAction_scalar]
    rw [←Complex.coe_smul,smul_comm Complex.I]
    norm_num
  rw [←hEq] at h
  exact h
include K hi he in
theorem actualEvenPoint_shell {θ:ℝ} (hθ:0<θ)
    (f d:𝓢(Momentum,ℂ)) (hd:∀ k,d k*(⟪k,nullChart 0⟫_ℝ:ℂ)=f k)
    (M N:ℝ)
    (hQ:‖shellRead d θ (S.moving (physicalPoint (X.fields.form (K.qLabel 0 i)) E 0) E 1)‖≤M)
    (hB:‖shellRead d θ (S.moving (physicalPoint (X.fields.form (K.barLabel 0 i)) E 0) E 1)‖≤N):
    ‖shellRead f θ (S.moving (physicalPoint (X.fields.form i) E 0) E 1)‖≤2*√E*(M+N)/θ:=by
  let G:=X.fields.susy
  let Q:=G.cutQ X.energy he.le 0
  let V:=G.cutBar X.energy he.le 0
  let P:=(1/2:ℂ) • (Q*V+V*Q)
  let Y:=physicalPoint (X.fields.form i) E 0
  let A:=S.moving Y E 1
  have hA:RegularBand A:=S.moving_regular Y he.le 1
  have hm:Q*V+V*Q=(2:ℂ) • P:=by unfold P;module
  have hq :∀ x:Momentum, bandAct Q false (A x)=descentPhase •
      S.moving (physicalPoint (X.fields.form (K.qLabel 0 i)) E 0) E 1 x:=by
    intro x
    unfold A JointSpectrum.moving Y
    rw [one_smul,show compressed (S.cut E) (physicalPoint (X.fields.form i) E 0)=
      physicalPoint (X.fields.form i) E 0 from physicalPoint_nested _ le_rfl _,
      show compressed (S.cut E) (physicalPoint (X.fields.form (K.qLabel 0 i)) E 0)=
      physicalPoint (X.fields.form (K.qLabel 0 i)) E 0 from physicalPoint_nested _ le_rfl _,
      ←actualPhysicalPoint_transport X i E x,←actualPhysicalPoint_transport X (K.qLabel 0 i) E x]
    exact actualPointBand_Q X K i hi he.le 0 x
  have hv :∀ x:Momentum, bandAct V false (A x)=descentPhase •
      S.moving (physicalPoint (X.fields.form (K.barLabel 0 i)) E 0) E 1 x:=by
    intro x
    unfold A JointSpectrum.moving Y
    rw [one_smul,show compressed (S.cut E) (physicalPoint (X.fields.form i) E 0)=
      physicalPoint (X.fields.form i) E 0 from physicalPoint_nested _ le_rfl _,
      show compressed (S.cut E) (physicalPoint (X.fields.form (K.barLabel 0 i)) E 0)=
      physicalPoint (X.fields.form (K.barLabel 0 i)) E 0 from physicalPoint_nested _ le_rfl _,
      ←actualPhysicalPoint_transport X i E x,←actualPhysicalPoint_transport X (K.barLabel 0 i) E x]
    exact actualPointBand_bar X K i hi he.le 0 x
  have hq' :‖shellRead d θ (fun x=>bandAct Q false (A x))‖≤M:=by
    unfold shellRead
    simp_rw [hq,smul_comm _ descentPhase]
    rw [integral_smul,norm_smul,descentPhase_norm,one_mul]
    exact hQ
  have hv' :‖shellRead d θ (fun x=>bandAct V false (A x))‖≤N:=by
    unfold shellRead
    simp_rw [hv,smul_comm _ descentPhase]
    rw [integral_smul,norm_smul,descentPhase_norm,one_mul]
    exact hB
  have hLine:∀ x,HasLineDerivAt ℝ A (translationAction P (A x)) x (nullChart 0):=
    actualMoving_null_zero X he Y
  have h1:=bandAct_bound (X.charge_norm he.le 0).1 true hv'
  have h2:=bandAct_bound (X.charge_norm he.le 0).2 true hq'
  have h:‖bandAct Q true (shellRead d θ (fun x=>bandAct V false (A x)))+
      bandAct V true (shellRead d θ (fun x=>bandAct Q false (A x)))‖≤4*√E*N+4*√E*M:=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [←hA.read_mixed hm,norm_smul (2:ℂ) (shellRead d θ (fun x=>translationAction P (A x))),Complex.norm_ofNat,shell_derivative_norm hA (hA.derivative hm) hLine hθ hd] at h
  change ‖shellRead f θ A‖≤_
  apply (le_div_iff₀ hθ).2
  linarith
#print axioms XuGap.actualRealCut_zero_square
#print axioms XuGap.actualMoving_null_zero
#print axioms XuGap.actualEvenPoint_shell
end XuGap
