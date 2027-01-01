import Step05ActualNativeLocalBothCompositionPrice432
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Fixed finite-dimensional actual implicit branch ψ has uniform
higher derivative prices on a genuine small closed neighborhood of
its flat ambient bank, at every fixed finite order K. The neighborhood
and derivative cap are chosen before all physical periods and inputs.
No extension or arbitrary fitted branch is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ContDiff Topology BigOperators

theorem rawTopNativeFixedOuterCompactOrder432
    {F G:Type}[NormedAddCommGroup F][NormedSpace ℝ F][FiniteDimensional ℝ F]
      [NormedAddCommGroup G][NormedSpace ℝ G]
    (g:F→G)(z:F)(hg:ContDiffAt ℝ ⊤ g z)(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀y:F,dist y z≤r→ContDiffAt ℝ K g y∧
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k g y‖≤C:=by
  classical
  have hgc:ContDiffWithinAt ℝ ⊤ g Set.univ z:=hg.contDiffWithinAt
  obtain ⟨s,hs,hz,hG⟩:=hgc.contDiffOn' (m:=(K:ℕ∞ω)) (by simp) (by simp)
  have hOn:ContDiffOn ℝ K g s:=by simpa using hG
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  let δ:=r/2
  have hδ:0<δ:=by unfold δ;linarith
  have hsub:Metric.closedBall z δ⊆s:= (Metric.closedBall_subset_ball (by unfold δ;linarith)).trans hball
  have hAt(y:F)(hy:y∈Metric.closedBall z δ):ContDiffAt ℝ K g y:=hOn.contDiffAt (hs.mem_nhds (hsub hy))
  have hC(j:Fin (K+1)):∃B:ℝ,0≤B∧∀y:F,y∈Metric.closedBall z δ→‖iteratedFDeriv ℝ j.val g y‖≤B:=by
    obtain ⟨B,hB⟩:∃B:ℝ,∀y:F,y∈Metric.closedBall z δ→‖iteratedFDeriv ℝ j.val g y‖≤B:=
      (isCompact_closedBall z δ).exists_bound_of_continuousOn (fun y hy=>
        -- The continuous derivative itself is bounded by its norm.
        ((hAt y hy).continuousAt_iteratedFDeriv (by exact_mod_cast (show j.val≤K by omega))).continuousWithinAt)
    exact ⟨max B 0,le_max_right _ _,fun y hy=>(hB y hy).trans (le_max_left _ _)⟩
  choose B hB0 hB using hC
  let C:=1+∑j:Fin (K+1),B j
  have hC1:1≤C:=by
    have hh:0≤∑j:Fin (K+1),B j:=Finset.sum_nonneg (fun j _=>hB0 j)
    unfold C;linarith
  refine ⟨δ,C,hδ,hC1,?_⟩
  intro y hy
  have hy':y∈Metric.closedBall z δ:=hy
  refine ⟨hAt y hy',?_⟩
  intro k hk
  let j:Fin (K+1):=⟨k,by omega⟩
  have h1:B j≤∑i:Fin (K+1),B i:=Finset.single_le_sum (f:=B) (fun i _=>hB0 i) (Finset.mem_univ j)
  exact (hB j y hy').trans (by unfold C;linarith)

theorem rawTopNativeFixedOuterCompactComposition432
    {F G:Type}[NormedAddCommGroup F][NormedSpace ℝ F][FiniteDimensional ℝ F]
      [NormedAddCommGroup G][NormedSpace ℝ G]
    (g:F→G)(z:F)(hg:ContDiffAt ℝ ⊤ g z)(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(f:E→F)(x:E),dist (f x) z≤r→ContDiffAt ℝ K f x→∀D:ℝ,
      (∀ i : ℕ, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f x‖≤D^i)→
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (g∘f) x‖≤k.factorial*C*D^k:=by
  obtain ⟨r,C,hr,hC,hG⟩:=rawTopNativeFixedOuterCompactOrder432 g z hg K
  refine ⟨r,C,hr,hC,?_⟩
  intro E _ _ f x hx hf D hD k hk
  have h:=hG (f x) hx
  exact rawTopNativeLocalBothCompositionPrice432 f g x k (hf.of_le (by exact_mod_cast hk))
    (h.1.of_le (by exact_mod_cast hk)) C D (fun i hi=>h.2 i (hi.trans hk))
    (fun i h1 hi=>hD i h1 (hi.trans hk))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedOuterCompactOrder432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedOuterCompactComposition432
