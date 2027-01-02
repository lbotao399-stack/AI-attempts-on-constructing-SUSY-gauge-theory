import Step05ActualNativeLiftedDescriptorPeriodization432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualAffinePeriodizedEndSigned432(x:LiftVector)(p:List Step):
    endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
      rawTopNativePeriodizeLiftSite432 (n:=n) (fun j=>x j+signedNet p j):=by
  induction p generalizing x with
  | nil=>simp [endSigned,signedNet]
  | cons s p ih=>
    rw [endSigned,←rawTopNativePeriodizedStepEnd432,ih]
    congr 1
    funext j
    have h:=signedNet_append [s] p j
    change signedNet (s::p) j=signedNet [s] j+signedNet p j at h
    simp [rawTopNativeLiftedStepEnd432,h,add_assoc]

theorem actualAffinePeriodizedCanonicalEnd432(x z:LiftVector):
    endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) x) (canonicalRoute z)=
      rawTopNativePeriodizeLiftSite432 (n:=n) (x+z):=by
  rw [actualAffinePeriodizedEndSigned432]
  congr 1
  funext j
  simp [canonicalRoute_net,Pi.add_apply]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffinePeriodizedCanonicalEnd432
