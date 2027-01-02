import Step05ActualNativePhysicalPathDerivative432
import ActualOldNativeCenteredRootReadUnified432

/-! Literal integer-cover ordered descriptors and their exact native
torus reduction. The true negative predecessor is retained, and all
repeated occurrences survive periodization. This is the local source
registration needed for cross-period physical jets. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
abbrev RawTopNativeLiftedDescriptor432:Type:=(LiftVector×Fin 4)×Bool

def rawTopNativeLiftedStepEnd432(x:LiftVector)(s:Step):LiftVector:=fun k=>x k+signedNet [s] k

def rawTopNativeLiftedStepDescriptor432(x:LiftVector)(s:Step):RawTopNativeLiftedDescriptor432:=
  match s with
  | .inl j=>((x,j),true)
  | .inr j=>((rawTopNativeLiftedStepEnd432 x s,j),false)

def rawTopNativeLiftedPathDescriptors432(x:LiftVector):List Step→List RawTopNativeLiftedDescriptor432
  | []=>[]
  | s::p=>rawTopNativeLiftedStepDescriptor432 x s::rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedStepEnd432 x s) p

variable {n:ℕ}[NeZero n]
def rawTopNativePeriodizeLiftSite432(z:LiftVector):Site n:=
  actualA0OriginalNativeSiteOfCoord432 (fun k=>(z k:ZMod n))

def rawTopNativePeriodizeLiftDescriptor432(d:RawTopNativeLiftedDescriptor432):RawTopNativePhysicalDescriptor432 n:=
  ((rawTopNativePeriodizeLiftSite432 d.1.1,d.1.2),d.2)

theorem rawTopNativePeriodizedStepEnd432(x:LiftVector)(s:Step):
    rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedStepEnd432 x s)=
      stepEnd (rawTopNativePeriodizeLiftSite432 (n:=n) x) s:=by
  have he:actualA0OriginalNativeSiteCoord432 (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedStepEnd432 x s))=
      actualA0OriginalNativeSiteCoord432 (stepEnd (rawTopNativePeriodizeLiftSite432 (n:=n) x) s):=by
    funext k
    rw [actualA0OriginalNativeStepCoord432]
    simp only [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432,rawTopNativeLiftedStepEnd432,Int.cast_add]
  simpa only [actualA0OriginalNativeSiteCoordInv432] using congrArg actualA0OriginalNativeSiteOfCoord432 he

theorem rawTopNativePeriodizedStepDescriptor432(x:LiftVector)(s:Step):
    rawTopNativePeriodizeLiftDescriptor432 (n:=n) (rawTopNativeLiftedStepDescriptor432 x s)=
      rawTopNativeStepDescriptor432 (rawTopNativePeriodizeLiftSite432 (n:=n) x) s:=by
  cases s with
  | inl j=>rfl
  | inr j=>
    change (((rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedStepEnd432 x (.inr j))),j),false)=
      ((retreat (rawTopNativePeriodizeLiftSite432 (n:=n) x) j,j),false)
    rw [rawTopNativePeriodizedStepEnd432]
    rfl

theorem rawTopNativePeriodizedPathDescriptors432(x:LiftVector)(p:List Step):
    (rawTopNativeLiftedPathDescriptors432 x p).map (rawTopNativePeriodizeLiftDescriptor432 (n:=n))=
      rawTopNativePathDescriptors432 (rawTopNativePeriodizeLiftSite432 (n:=n) x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativeLiftedPathDescriptors432,List.map_cons,rawTopNativePathDescriptors432]
    rw [rawTopNativePeriodizedStepDescriptor432,ih,rawTopNativePeriodizedStepEnd432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedStepEnd432
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedPathDescriptors432
