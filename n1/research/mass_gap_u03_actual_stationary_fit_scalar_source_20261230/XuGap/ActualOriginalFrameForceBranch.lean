import XuGap.ActualOriginalFrameDerivativeContraction
namespace XuGap
noncomputable section
open Set Filter Function Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Literal actual November (9.12) scaled frame force F on its fixed
mean-zero chart, along a complex source direction. Quarter force
and derivative caps produce an actual analytic zero of that F;
no independent root or branch assumed. -/
theorem actualOriginalFrameForceBranch (F:ℂ × E→E) (D:ℂ→E→E→L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U) (r : ℝ) (hr : 0≤r)
    (hF : DifferentiableOn ℂ F (U ×ˢ Metric.closedBall (0:E) r))
    (h0 : ∀ z∈U, ‖F (z,0)‖≤r/4)
    (hDer : ∀ z∈U, ∀ x:E, ‖x‖≤r → HasFDerivAt (fun w=>F (z,w)) (D z x) x)
    (hCap : ∀ z∈U, ∀ x:E, ‖x‖≤r → ‖ContinuousLinearMap.id ℂ E-D z x‖≤1/4) :
    ∃ f : ℂ→E, DifferentiableOn ℂ f U ∧
      (∀ z∈U, ‖f z‖≤r/3 ∧ F (z,f z)=0) := by
  let T:ℂ×E→E:=fun p=>p.2-F p
  have hT:DifferentiableOn ℂ T (U ×ˢ Metric.closedBall (0:E) r):=differentiableOn_snd.sub hF
  have ht0 : ∀ z∈U, ‖T (z,0)‖≤r/4 := by
    intro z hz
    simpa [T] using h0 z hz
  have hLip : ∀ z∈U, ∀ x y:E, ‖x‖≤r→‖y‖≤r→‖T (z,x)-T (z,y)‖≤(1/4:ℝ)*‖x-y‖ := by
    intro z hz x y hx hy
    exact actualOriginalFrameDerivativeContraction (fun w=>F (z,w)) (D z) r (hDer z hz) (hCap z hz) x y hx hy
  obtain ⟨f,hd,hf,_⟩ := actualOriginalFrameAnalyticBranch T U hU r hr hT ht0 hLip
  refine ⟨f,hd,fun z hz=>⟨(hf z hz).1,?_⟩⟩
  exact sub_eq_self.mp ((hf z hz).2 : f z-F (z,f z)=f z)
#print axioms actualOriginalFrameForceBranch
end
end XuGap
