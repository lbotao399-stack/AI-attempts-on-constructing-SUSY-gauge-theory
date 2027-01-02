import ActualBufferedPlaneLiftAP432
import ActualBufferedPlaneCore432
import YM.CF.Reed.Dance
/-! Literal AP opposite gauge-plane lift. At s=N the raw reflection
is the same wrapped gauge map as s=0, but its canonical old matter
CAR lift is minus the original one. On a homogeneous actual Fine
operator this is exactly its parity, not an arbitrary phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Rush YM.CF.Tulip YM.CF.Fock YM.CF.Nacre YM.CF.SU YM.CF.Levier YM.CF.Buffered YM.CF.Reed YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000

theorem actualBufferedPlaneAPOffset432(N:Side)(i:Axis):
    wrap N ((N.val:ℤ) • (step i:Cover))=0:=by
  funext j
  rw [Cube.wrap_here]
  simp only [Pi.zero_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
theorem actualBufferedPlaneAPPeriods432(N:Side)(i:Axis):
    Rush.periods N ((N.val:ℤ) • (step i:Cover))=step i:=by
  funext j
  unfold Rush.periods
  change ((N.val:ℤ)*(step i:Cover) j)/(N.val:ℤ)=(step i:Cover) j
  rw [mul_comm,Int.mul_ediv_cancel _ (by exact_mod_cast N.property.ne')]
theorem actualBufferedPlaneAPFee432(i:Axis):Rush.fee (step i:Cover)=(-1:ℂ):=by
  unfold Rush.fee
  rw [Finset.prod_eq_single i]
  · simp [Lattice.step]
  · intro j hj hji;simp [Lattice.step,hji]
  · simp
theorem actualBufferedOppositePlaneAP432(N:Side)(i:Axis)(U:UNI SpinIdx):
    (prepU (plane i (N.val:ℤ)) U inert N).val= -(prepU (plane i 0) U inert N).val:=by
  have hh:=YM.CF.Levier.utu false U N (Signed.mirror i) ((N.val:ℤ) • step i) 0
    (by rw [actualBufferedPlaneAPOffset432,map_zero])
  have h0:plane i 0=⟨Signed.mirror i,0⟩:=by simp [plane]
  have h1:plane i (N.val:ℤ)=⟨Signed.mirror i,(N.val:ℤ) • step i⟩:=rfl
  have he (a:Shape): (prepU a U (YM.CF.Spire.xtra false) N).val=(prepU a U inert N).val:=rfl
  change (prepU (plane i (N.val:ℤ)) U (YM.CF.Spire.xtra false) N).val=
    Rush.fee (Rush.periods N ((N.val:ℤ) • step i)-Rush.periods N 0) •
      (prepU (⟨Signed.mirror i,0⟩:Shape) U (YM.CF.Spire.xtra false) N).val at hh
  rw [he,he,←h0] at hh
  rw [actualBufferedPlaneAPPeriods432,show Rush.periods N (0:Cover)=0 from by ext i;simp [Rush.periods],
    sub_zero,actualBufferedPlaneAPFee432,neg_one_smul] at hh
  exact hh

theorem actualBufferedThetaParitySign432{n:Type*}[Fintype n][LinearOrder n]
    (U V:UNI n)(h:U.val= -V.val){s t:Finset n}{b:Bool}{A:FC n}(hA:Fine s t b A):
    theta U A=(if b then (-1:ℂ) else 1) • theta V A:=by
  induction hA with
  | empty=>simp [theta_zero]
  | one=>simp [theta_one]
  | seed i hi=>
    by_cases hs:i∈s
    · rw [show (think s).term i=put i from if_pos hs,theta_up,theta_up,h,act_neg]
      simp [remove]
    · rw [show (think s).term i= -takeF i from if_neg hs]
      simp only [show -(takeF i) = (-1:ℂ) • takeF i by simp,theta_smul,star_neg,star_one,theta_down,h,act_neg,ite_true]
      simp [smul_smul]
  | grow h1 h2 ih1 ih2=>
    rw [theta_mul,theta_mul,ih1,ih2,smul_mul_smul_comm]
    rename_i O Q a b
    cases a <;>cases b <;>simp
  | add h1 h2 ih1 ih2=>rw [theta_add,theta_add,ih1,ih2,smul_add]
  | scale h c ih=>rw [theta_smul,theta_smul,ih,smul_comm]
end
end Paper
#print axioms Paper.actualBufferedOppositePlaneAP432
#print axioms Paper.actualBufferedThetaParitySign432
