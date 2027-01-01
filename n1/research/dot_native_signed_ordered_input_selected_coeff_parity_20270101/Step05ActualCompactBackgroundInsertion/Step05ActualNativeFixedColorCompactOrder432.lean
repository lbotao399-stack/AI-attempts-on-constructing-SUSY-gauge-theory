import Step05ActualNativeDescriptorUniformJet432
import Step05ActualNativeLocalLinearJetNormAt432

/-! Actual fixed three-color positive/inverse compact factors admit
uniform derivative prices through arbitrary finite order K on the
closed unit ball of the fixed chart, before all physical periods.
This is a genuine compact fixed-dimension estimate, not a sum over
physical stored links. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
local notation "C"=>Fin 3→ℝ

theorem rawTopNativeFixedColorCompactOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀s:Bool,∀k:ℕ,k≤K→∀v:C,‖v‖≤1→
      ‖iteratedFDeriv ℝ k (rawTopNativeFixedColorFactor432 s) v‖≤D^k:=by
  classical
  have hC(s:Bool)(j:Fin (K+1)):∃B:ℝ,0≤B∧∀v:C,‖v‖≤1→
      ‖iteratedFDeriv ℝ j.val (rawTopNativeFixedColorFactor432 s) v‖≤B:=by
    obtain ⟨B,hB⟩:= (isCompact_closedBall (0:C) 1).exists_bound_of_continuousOn
      ((rawTopNativeFixedColorFactorSmooth432 s).continuous_iteratedFDeriv (by simp : (j.val:ℕ∞ω)≤⊤)).continuousOn
    exact ⟨max B 0,le_max_right _ _,fun v hv=>(hB v (by simpa [Metric.mem_closedBall,dist_zero_right] using hv)).trans (le_max_left _ _)⟩
  choose B hB0 hB using hC
  let D:=1+∑s:Bool,∑j:Fin (K+1),B s j
  have hD:1≤D:=by
    have hh:0≤∑s:Bool,∑j:Fin (K+1),B s j:=Finset.sum_nonneg (fun s _=>Finset.sum_nonneg (fun j _=>hB0 s j))
    unfold D
    linarith
  refine ⟨D,hD,?_⟩
  intro s k hk v hv
  by_cases hk0:k=0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    cases s <;>simp [rawTopNativeFixedColorFactor432,fund_norm_one]
  let j:Fin (K+1):=⟨k,by omega⟩
  have h1:B s j≤∑i:Fin (K+1),B s i:=Finset.single_le_sum (f:=B s) (fun i _=>hB0 s i) (Finset.mem_univ j)
  have h2:(∑i:Fin (K+1),B s i)≤∑t:Bool,∑i:Fin (K+1),B t i:=
    Finset.single_le_sum (f:=fun t:Bool=>∑i:Fin (K+1),B t i) (fun t _=>Finset.sum_nonneg (fun i _=>hB0 t i)) (Finset.mem_univ s)
  have h3:B s j≤D:=by unfold D;linarith [h1.trans h2]
  exact (hB s j v hv).trans (h3.trans (by simpa using pow_le_pow_right₀ hD (show 1≤k by omega)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedColorCompactOrder432
