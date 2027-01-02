import Step05ActualNativeL0FamilyFactors432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 2000000
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance l0LimN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance l0LimM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance l0LimMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local notation "η"=>rawTopNativeT0PhysicalSplitRate432 step/2
local notation "KT"=>rawTopNativeT0PhysicalSplitCap432 step
theorem rawTopNativeT0PowerTimesRectCauchy432(k:ℕ)
    (B:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (KB:ℝ)(hKB:0≤KB)
    (hCap:∀ᶠ n:ℕ in atTop,
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 (NF n) (MC n) step.L)
        (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L) η (B n) KB)
    (hB:∀x y r s c d,CauchySeq (rawTopNativeGaugeJointExpandEntry432 step B x y r s c d))
    (x y:LiftVector)(r:MidResidue step.L)(s:RawTopBlochSlot432 step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeGaugeJointExpandEntry432 step (fun n=>rawTopNativeT0PowerFamily432 step (k+1) n*B n) x y r s c d):=by
  have hη:0<η:=by
    have h:0<rawTopNativeT0PhysicalSplitRate432 step:=(rawTopNativeT0PhysicalSplitWeighted432 (N:=NF 0) (M:=MC 0) step rfl 1).1
    positivity
  have hKT:0≤KT:=by
    have h:0≤KT^1:=(rawTopNativeT0PhysicalSplitWeighted432 (N:=NF 0) (M:=MC 0) step rfl 1).2.1
    simpa using h
  obtain ⟨R,hR⟩:=rawTopNativeLiftedCoordinateListBound432 [x,y]
  refine rawTopNativeGaugeJointProductEventuallyCauchy432 step (rawTopNativeT0PowerFamily432 step (k+1)) B η (KT^(k+1)) KB hη (pow_nonneg hKT _) hKB ?_ (rawTopNativeT0PowerFamilyCauchy432 step k) hB x y r s c d R (hR x (by simp)) (hR y (by simp))
  · filter_upwards [hCap] with n hn
    exact ⟨(rawTopNativeT0PhysicalSplitWeighted432 (N:=NF n) (M:=MC n) step rfl (k+1)).2,hn⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PowerTimesRectCauchy432
