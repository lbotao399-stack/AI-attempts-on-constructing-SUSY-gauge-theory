import ActualOldNativeLocalC2Series432
import Mathlib.Analysis.Normed.Group.InfiniteSum
namespace Step17Source.Occupied.Marked
open scoped Topology
open Set Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {α E F:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]

/-- The actual local series derivatives equal the sums of the individual
Fréchet derivatives. Bounds are numerical sums of the same fixed
positive coefficient prices, not derivatives of a fitted limit. -/
theorem actualNativeLocalSeriesDerivativePrice432
    (f:α→E→F)(s:Set E)(hs:IsOpen s)(hc:IsPreconnected s)
    (x₀:E)(hx₀:x₀∈s)
    (B0 B1 B2:α→ℝ)(hB0:Summable B0)(hB1:Summable B1)(hB2:Summable B2)
    (hF:∀i,ContDiff ℝ 2 (f i))
    (h0:∀i x,x∈s→‖f i x‖≤B0 i)
    (h1:∀i x,x∈s→‖fderiv ℝ (f i) x‖≤B1 i)
    (h2:∀i x,x∈s→‖fderiv ℝ (fderiv ℝ (f i)) x‖≤B2 i)
    (x:E)(hx:x∈s):
    let F₀:=fun y=>∑'i,f i y
    fderiv ℝ F₀ x=(∑'i,fderiv ℝ (f i) x) ∧
    fderiv ℝ (fderiv ℝ F₀) x=(∑'i,fderiv ℝ (fderiv ℝ (f i)) x) ∧
    ‖F₀ x‖≤∑'i,B0 i ∧
    ‖fderiv ℝ F₀ x‖≤∑'i,B1 i ∧
    ‖fderiv ℝ (fderiv ℝ F₀) x‖≤∑'i,B2 i:=by
  let F₀:=fun y=>∑'i,f i y
  let F₁:=fun y=>∑'i,fderiv ℝ (f i) y
  let F₂:=fun y=>∑'i,fderiv ℝ (fderiv ℝ (f i)) y
  have hFd:∀i,ContDiff ℝ 1 (fderiv ℝ (f i)):=fun i=>(hF i).fderiv_right (by norm_num)
  have hd₀:∀y∈s,HasFDerivAt F₀ (F₁ y) y:=by
    intro y hy
    exact hasFDerivAt_tsum_of_isPreconnected hB1 hs hc
      (fun i y _=>((hF i).differentiable (by norm_num) y).hasFDerivAt)
      h1 hx₀ (Summable.of_norm_bounded hB0 (fun i=>h0 i x₀ hx₀)) hy
  have hd₁:∀y∈s,HasFDerivAt F₁ (F₂ y) y:=by
    intro y hy
    exact hasFDerivAt_tsum_of_isPreconnected hB2 hs hc
      (fun i y _=>((hFd i).differentiable (by norm_num) y).hasFDerivAt)
      h2 hx₀ (Summable.of_norm_bounded hB1 (fun i=>h1 i x₀ hx₀)) hy
  have heq:fderiv ℝ F₀ =ᶠ[𝓝 x] F₁:=by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact (hd₀ y hy).fderiv
  have hD0:fderiv ℝ F₀ x=F₁ x:=(hd₀ x hx).fderiv
  have hD1:fderiv ℝ (fderiv ℝ F₀) x=F₂ x:=(heq.fderiv_eq).trans (hd₁ x hx).fderiv
  have hprice {G:Type}[NormedAddCommGroup G][NormedSpace ℝ G][CompleteSpace G]
      (u:α→G)(B:α→ℝ)(hB:Summable B)(hu:∀i,‖u i‖≤B i):‖∑'i,u i‖≤∑'i,B i:=by
    have hs:Summable (fun i=>‖u i‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hu hB
    exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hu hs hB)
  refine ⟨hD0,hD1,?_,?_,?_⟩
  · exact hprice _ B0 hB0 (fun i=>h0 i x hx)
  · rw [hD0]; exact hprice _ B1 hB1 (fun i=>h1 i x hx)
  · rw [hD1]; exact hprice (fun i=>fderiv ℝ (fderiv ℝ (f i)) x) B2 hB2 (fun i=>h2 i x hx)
#print axioms actualNativeLocalSeriesDerivativePrice432
end
end Step17Source.Occupied.Marked
