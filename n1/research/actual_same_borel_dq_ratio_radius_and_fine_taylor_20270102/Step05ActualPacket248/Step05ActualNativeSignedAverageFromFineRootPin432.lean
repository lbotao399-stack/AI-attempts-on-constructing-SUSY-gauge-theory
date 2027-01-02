import Step05ActualNativeSignedAveragedTensor432
import Step05ActualNativeRootPinAlgebra432

/-! True literal signed root and slot reindex paid by an actual
unsigned root/pin estimate on the fine metric, with exactly the
same full numbered coefficient roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)
local instance signedRebindN:NeZero N.val:=⟨N.ne_zero⟩
local instance signedRebindM:NeZero M.val:=⟨M.ne_zero⟩
local instance signedRebindFineMetric:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local instance signedRebindCoarseMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "R"=>Site N.val
variable {k:ℕ}

theorem rawTopNativeSignedAverageFromFineRootPin432(L:ℕ)(hNM:N.val=L*M.val)(ρ σ:ℝ)
    (hρ:0≤ρ)(hσ:4*ρ≤σ)(cut center:RawTopOrdinaryCoordinate432 N)
    (T:R→(Fin k→S)→ℝ)(B:ℝ)
    (h:rawTopNativeRootPinBound432 (nativeCenteredParent (m:=N.val) 1)
      (fun q:S=>nativeCenteredParent (m:=N.val) 1 q.1.1) σ T B):
    rawTopNativeRootPinBound432 (rawTopNativeSignedAverageAnchor432 N M L cut center)
      (fun q:S=>nativeCenteredParent (m:=M.val) L q.1.1) ρ
      (rawTopNativeSignedAverageRootTensor432 N T cut center) ((Real.exp ρ)^k*B):=by
  have h0:=rawTopNativeRootPinWeak432 (nativeCenteredParent (m:=N.val) 1)
    (fun q:S=>nativeCenteredParent (m:=N.val) 1 q.1.1) (4*ρ) σ hσ T B h
  have hRoot(x:R):∑q:Fin k→S,|T x q| *rawTopNativeFineSupTensorWeight432 N (4*ρ) x q≤B:=by
    simp_rw [rawTopNativeFineSupTensorWeightEq432 N]
    exact h0.2.1 x
  have hPin(s:Fin k)(q0:S):(∑x:R,∑q:Fin k→S,if q s=q0 then |T x q| *
      rawTopNativeFineSupTensorWeight432 N (4*ρ) x q else 0)≤B:=by
    simp_rw [rawTopNativeFineSupTensorWeightEq432 N]
    exact h0.2.2 s q0
  have hp:=rawTopNativeSignedAverageRootPin432 N M L hNM ρ hρ cut center T B hRoot hPin
  exact ⟨mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) h.1,hp.1,hp.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedAverageFromFineRootPin432
