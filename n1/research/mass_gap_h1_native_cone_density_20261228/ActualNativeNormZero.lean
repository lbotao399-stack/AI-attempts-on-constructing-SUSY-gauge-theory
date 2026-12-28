import XuGap.ActualNoUltraLower
import XuGap.ActualNativeWitnessChoice
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0≤e n) (B : NativeCutBlocks S e)
theorem actualNativeNorm_tends_zero_of_noPoint
    (h : ∀ U : Ultrafilter ℕ, (U:Filter ℕ)≤atTop →
      ∀ (u v : ActualUltraPreHilbert U S e he) (c : ℝ), 0<c →
      ¬∀ᶠ i in (U:Filter ℕ), c≤(⟪u.seq.val i,B.data 1 1 i (v.seq.val i)⟫_ℂ).re) :
    Tendsto (fun i => ‖B.data 1 1 i‖) atTop (𝓝 0) := by
  apply actual_nonnegative_tendsto_zero_of_no_ultraLower _ (fun i => ContinuousLinearMap.opNorm_nonneg _) 
  intro U hU c hc hw
  obtain ⟨u,v,hw'⟩ := actualNativeWitness_of_normLower U S e he B c hc hw
  exact h U hU u v (c^2) (by positivity) hw'

#print axioms XuGap.ActualUltraPreHilbert.actualNativeNorm_tends_zero_of_noPoint
end ActualUltraPreHilbert
end XuGap
