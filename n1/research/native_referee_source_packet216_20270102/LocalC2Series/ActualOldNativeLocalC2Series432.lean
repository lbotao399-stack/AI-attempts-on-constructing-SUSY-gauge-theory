import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp
/-! Local C² dominated differentiation on one actual common open
ball; no artificial global extension needed. Actual label population
and coefficient/first/second derivative prices to be supplied by the
caller. -/
noncomputable section
open scoped Topology
open Set Filter
namespace Step17Source.Occupied.Marked
theorem actualOldNativeLocalC2Series432
    {α E F:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
    (f:α→E→F)(s:Set E)(hs:IsOpen s)(hc:IsPreconnected s)
    (x₀:E)(hx₀:x₀∈s)
    (B0 B1 B2:α→ℝ)(hB0:Summable B0)(hB1:Summable B1)(hB2:Summable B2)
    (hF:∀i,ContDiff ℝ 2 (f i))
    (h0:∀i x,x∈s→‖f i x‖≤B0 i)
    (h1:∀i x,x∈s→‖fderiv ℝ (f i) x‖≤B1 i)
    (h2:∀i x,x∈s→‖fderiv ℝ (fderiv ℝ (f i)) x‖≤B2 i):
    ContDiffOn ℝ 2 (fun x=>∑'i,f i x) s:=by
  let F₀:=fun x=>∑'i,f i x
  let F₁:=fun x=>∑'i,fderiv ℝ (f i) x
  let F₂:=fun x=>∑'i,fderiv ℝ (fderiv ℝ (f i)) x
  have hFd:∀i,ContDiff ℝ 1 (fderiv ℝ (f i)):=fun i=>(hF i).fderiv_right (by norm_num)
  have hFdd:∀i,ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (f i))):=fun i=>(hFd i).fderiv_right (by norm_num)
  have hd₀:∀x∈s,HasFDerivAt F₀ (F₁ x) x:=by
    intro x hx
    exact hasFDerivAt_tsum_of_isPreconnected hB1 hs hc
      (fun i x _=>((hF i).differentiable (by norm_num) x).hasFDerivAt)
      h1 hx₀ (Summable.of_norm_bounded hB0 (fun i=>h0 i x₀ hx₀)) hx
  have hd₁:∀x∈s,HasFDerivAt F₁ (F₂ x) x:=by
    intro x hx
    exact hasFDerivAt_tsum_of_isPreconnected hB2 hs hc
      (fun i x _=>((hFd i).differentiable (by norm_num) x).hasFDerivAt)
      h2 hx₀ (Summable.of_norm_bounded hB1 (fun i=>h1 i x₀ hx₀)) hx
  have hC₂:ContinuousOn F₂ s:=continuousOn_tsum
    (fun i=>(hFdd i).continuous.continuousOn) hB2 h2
  have hC₁:ContDiffOn ℝ 1 F₁ s:=by
    rw [show (1:WithTop ℕ∞)=0+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx=>(hd₁ x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply (contDiffOn_zero.mpr hC₂).congr
    intro x hx
    exact (hd₁ x hx).fderiv
  change ContDiffOn ℝ 2 F₀ s
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun x hx=>(hd₀ x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply hC₁.congr
  intro x hx
  exact (hd₀ x hx).fderiv
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalC2Series432
