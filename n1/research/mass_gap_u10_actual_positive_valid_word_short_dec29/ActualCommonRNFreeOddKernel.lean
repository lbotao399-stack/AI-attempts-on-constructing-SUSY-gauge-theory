import XuGap.ActualCommonRNFreeOddProfile
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
/-- Original Euclidean axis 4 is placed in coordinate 0 here. The
other three slots are unchanged spatial coordinates. Reflection
of first field x gives displacement time −x0−y0. -/
def actualFreeOddSepTime (p:Momentum×Momentum):ℝ:=p.1 0+p.2 0
def actualFreeOddSepPlane (p:Momentum×Momentum):ℝ:=
  (p.1 1-p.2 1)^2+(p.1 2-p.2 2)^2
def actualFreeOddSepSq (p:Momentum×Momentum):ℝ:=
  actualFreeOddSepTime p^2+actualFreeOddSepPlane p+(p.1 3-p.2 3)^2
/-- Real part of the original reflected spatial F12·X diagonal.
The spatial Clifford products γ4γj are anti-Hermitian, so their
diagonal contributes no real part; the time coefficient is positive
in reflected-then-positive order. Maxwell factor is the two mixed
derivatives in Matching (3); factor 3 is the original color sum. -/
def actualFreeOddKernel (p:Momentum×Momentum):ℝ:=
  3*((4*actualFreeOddSepSq p-8*actualFreeOddSepPlane p)/
      (Real.pi^2*(actualFreeOddSepSq p)^3))*
    (actualFreeOddSepTime p/(Real.pi^2*(actualFreeOddSepSq p)^2))
def actualFreeOddCenter:Momentum:=EuclideanSpace.single (0:Fin 4) (1/2:ℝ)
theorem actualFreeOddKernel_center:
    actualFreeOddKernel (actualFreeOddCenter,actualFreeOddCenter)=12/Real.pi^4:=by
  unfold actualFreeOddKernel actualFreeOddSepSq actualFreeOddSepPlane actualFreeOddSepTime actualFreeOddCenter
  simp only [EuclideanSpace.single_apply]
  norm_num
  have hp:Real.pi≠0:=Real.pi_pos.ne'
  field_simp; ring
theorem actualFreeOddKernel_measurable:Measurable actualFreeOddKernel:=by
  unfold actualFreeOddKernel actualFreeOddSepSq actualFreeOddSepPlane actualFreeOddSepTime
  fun_prop
theorem actualFreeOddKernel_cont:ContinuousAt actualFreeOddKernel (actualFreeOddCenter,actualFreeOddCenter):=by
  have hSq:Continuous actualFreeOddSepSq:=by
    unfold actualFreeOddSepSq actualFreeOddSepPlane actualFreeOddSepTime
    fun_prop
  have hP:Continuous actualFreeOddSepPlane:=by unfold actualFreeOddSepPlane;fun_prop
  have hT:Continuous actualFreeOddSepTime:=by unfold actualFreeOddSepTime;fun_prop
  have he:actualFreeOddSepSq (actualFreeOddCenter,actualFreeOddCenter)=1:=by
    unfold actualFreeOddSepSq actualFreeOddSepPlane actualFreeOddSepTime actualFreeOddCenter
    norm_num [EuclideanSpace.single_apply]
  have hd3:Real.pi^2*(actualFreeOddSepSq (actualFreeOddCenter,actualFreeOddCenter))^3≠0:=by rw [he];positivity
  have hd2:Real.pi^2*(actualFreeOddSepSq (actualFreeOddCenter,actualFreeOddCenter))^2≠0:=by rw [he];positivity
  unfold actualFreeOddKernel
  exact ((continuousAt_const.mul (((continuousAt_const.mul hSq.continuousAt).sub
      (continuousAt_const.mul hP.continuousAt)).div
      (continuousAt_const.mul (hSq.continuousAt.pow 3)) hd3)).mul
    (hT.continuousAt.div (continuousAt_const.mul (hSq.continuousAt.pow 2)) hd2))
def actualFreeOddHalfBall:Set Momentum:={x | 0<x 0∧‖x‖<1}
theorem actualFreeOddCenter_mem:actualFreeOddCenter∈actualFreeOddHalfBall:=by
  constructor
  · norm_num [actualFreeOddCenter,EuclideanSpace.single_apply]
  · norm_num [actualFreeOddCenter]
theorem actualFreeOddHalfBall_open:IsOpen actualFreeOddHalfBall:=by
  change IsOpen ({x:Momentum|0<x 0}∩{x:Momentum|‖x‖<1})
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_norm continuous_const)
/-- A fixed normalized smooth profile in the original unit half ball
has a positive real reflected F·X test, with literal free kernel. -/
theorem actualFreeOddKernel_profile:
    ∃ b:ContDiffBump actualFreeOddCenter, tsupport (b.normed volume)⊆actualFreeOddHalfBall ∧
      Integrable (fun p:Momentum×Momentum=>b.normed volume p.1*b.normed volume p.2*actualFreeOddKernel p)
        ((volume:Measure Momentum).prod volume) ∧
      6/Real.pi^4≤∫ p:Momentum×Momentum,b.normed volume p.1*b.normed volume p.2*actualFreeOddKernel p
         ∂((volume:Measure Momentum).prod volume):=by
  have hp:0<actualFreeOddKernel (actualFreeOddCenter,actualFreeOddCenter):=by rw [actualFreeOddKernel_center];positivity
  obtain ⟨b,hs,hi,he⟩:=actualFreeOddPositiveProfile actualFreeOddKernel actualFreeOddKernel_measurable
    actualFreeOddCenter actualFreeOddHalfBall actualFreeOddHalfBall_open actualFreeOddCenter_mem actualFreeOddKernel_cont hp
  rw [actualFreeOddKernel_center] at he
  refine ⟨b,hs,hi,?_⟩
  convert he using 1; ring
#print axioms XuGap.actualFreeOddKernel_center
#print axioms XuGap.actualFreeOddKernel_measurable
#print axioms XuGap.actualFreeOddKernel_cont
#print axioms XuGap.actualFreeOddCenter_mem
#print axioms XuGap.actualFreeOddHalfBall_open
#print axioms XuGap.actualFreeOddKernel_profile
end XuGap
