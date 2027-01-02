import ActualPaperNativeOriginalCarrierPrimitiveEval432
import YM.CF.Fock.PfMinor
import YM.CF.Tap.Gamin
import YM.CF.Spire.Stand
/-! Literal original scaleZ preserves reference bra. Direct
one-dimensional Sea projector argument avoids heavy unrelated
Bloom.Flux/Sault closures. Uses original plankP commuting tickA and
invertible exp, same skyGlow reference, no denominator callback. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.SU YM.CF.Fock YM.CF.Tap YM.CF.Spire YM.CF.Tulip YM.CF.Rush YM.Lattice Matrix NormedSpace
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[LinearOrder n][Fintype n]
theorem actualBufferedSeaRead432(P A C:Op n)(x v:Wave n)(hp:IsStarProjection P)(hx:Sea P x)
    (hC:C*A=1)(hPA:Commute P A):
    let a:=skyGlow x A x
    a≠0∧inner ℂ x (acts (quant A) v)=a*inner ℂ x v:=by
  intro a
  have hx0:x≠0:=norm_pos_iff.mp (hx.2.symm ▸ zero_lt_one)
  have hcomm:=line_quant_comm hPA.eq.symm
  have he:acts (quant A) x=a • x:=by
    have h:=congrArg (fun T:FC n=>acts T x) hcomm
    rw [act_mul,act_mul,hx.1,Sea.scalar hp hx] at h
    exact h
  constructor
  · intro ha
    have h:acts (quant A) x=0:=by rw [he,ha,zero_smul]
    have k:=congrArg (acts (quant C)) h
    rw [←act_mul,←quant_mul,hC,quant_one,act_one,map_zero] at k
    exact hx0 k
  · have h:=congrArg (fun T:FC n=>acts T v) hcomm
    rw [act_mul,act_mul,Sea.scalar hp hx v,map_smul,he,Sea.scalar hp hx,smul_smul] at h
    have k:=smul_left_injective ℂ hx0 h
    exact k.symm.trans (mul_comm _ _)
theorem actualBufferedOriginalScaleRead432(N:Side)(Q:Op Slot)(v:Phys N):
    inner ℂ (mateK N) (scaleZ Q v)=inner ℂ (mateK N) v:=by
  let A:=-(plankP N Q)
  letI : NormedAlgebra ℚ (Op (Single N)):=NormedAlgebra.restrictScalars ℚ ℂ _
  have hC:exp (-A)*exp A=1:=by
    rw [←NormedSpace.exp_add_of_commute (Commute.refl A).neg_left,neg_add_cancel,exp_zero]
  have hP:IsStarProjection (tickA N):=by rw [touchP];exact cutM_idp _
  have hPA:Commute (tickA N) (exp A):=(Commute.exp_right (plank_tick Q).neg_right)
  have h:=actualBufferedSeaRead432 (tickA N) (exp A) (exp (-A)) (mateK N) v hP (tickB N) hC hPA
  unfold scaleZ
  change inner ℂ (mateK N) ((skyGlow (mateK N) (exp A) (mateK N))⁻¹ • acts (quant (exp A)) v)=_
  rw [inner_smul_right,h.2,←mul_assoc,inv_mul_cancel₀ h.1,one_mul]
end
end Paper
#print axioms Paper.actualBufferedSeaRead432
#print axioms Paper.actualBufferedOriginalScaleRead432
