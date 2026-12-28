import XuGap.ActualCenterPointTransport
import XuGap.ActualEvenPointShell
import XuGap.MovingDerivative
import XuGap.EvenBoost
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {E:ℝ} (he:0<E)
 (F G B:PointForm S.resolution.pieces)
 (hQRead:∀ x:Momentum,bandAct (X.fields.susy.cutQ X.energy he.le 0) false
   (S.moving (physicalPoint F E 0) E 1 x)=descentPhase • S.moving (physicalPoint G E 0) E 1 x)
 (hBRead:∀ x:Momentum,bandAct (X.fields.susy.cutBar X.energy he.le 0) false
   (S.moving (physicalPoint F E 0) E 1 x)=descentPhase • S.moving (physicalPoint B E 0) E 1 x)
include he hQRead hBRead in
theorem actualCenterEven_shell {θ:ℝ} (hθ:0<θ)
    (f d:𝓢(Momentum,ℂ)) (hd:∀ k,d k*(⟪k,nullChart 0⟫_ℝ:ℂ)=f k)
    (M N:ℝ)
    (hQ:‖shellRead d θ (S.moving (physicalPoint G E 0) E 1)‖≤M)
    (hB:‖shellRead d θ (S.moving (physicalPoint B E 0) E 1)‖≤N):
    ‖shellRead f θ (S.moving (physicalPoint F E 0) E 1)‖≤2*√E*(M+N)/θ:=by
  let U:=X.fields.susy
  let Q:=U.cutQ X.energy he.le 0
  let V:=U.cutBar X.energy he.le 0
  let P:=(1/2:ℂ) • (Q*V+V*Q)
  let Y:=physicalPoint F E 0
  let A:=S.moving Y E 1
  have hA:RegularBand A:=S.moving_regular Y he.le 1
  have hm:Q*V+V*Q=(2:ℂ) • P:=by unfold P;module
  have hq :∀ x:Momentum, bandAct Q false (A x)=descentPhase •
      S.moving (physicalPoint G E 0) E 1 x:=by
    exact hQRead
  have hv :∀ x:Momentum, bandAct V false (A x)=descentPhase •
      S.moving (physicalPoint B E 0) E 1 x:=by
    exact hBRead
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
#print axioms XuGap.actualCenterEven_shell
end XuGap
