import ActualFirstProtectedGraphLogFamily432
import Step05ActualOriginalCenteredForestLift432

/-! Concrete finite physical short post-probe registration. Box
is chosen from original path anchor/declared length BEFORE the
actual Used marginal; numerical probe list evaluates the SAME
copied/raw chart after that marginal is readmitted. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (a:NativeSite M.val)(R:ℕ)

def firstPostCoarseBoxSites432:Finset (Site M.val):=by
  classical
  exact Finset.univ.filter fun x=>nativeSupDist a (toNativeSite x)≤R

def firstPostMIDBoxSites432:Finset (Site N.val):=by
  classical
  exact Finset.univ.filter fun x=>nativeSupDist a (nativeCenteredParent (m:=M.val) L x)≤R

def firstPostRawBoxSites432:Finset (Site (N*2).val):=by
  classical
  exact Finset.univ.filter fun x=>nativeSupDist a
    (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x))≤R

def firstAllBoxLinks432 {n:ℕ}[NeZero n](X:Finset (Site n)):Finset (Link n):=
  X.product Finset.univ

variable {I:Type}[Fintype I][DecidableEq I]
local notation "SupRec"=>ActualFirstCompleteSupportRecord432 N M (I:=I)

/-- Add the actual whole probe rectangle and every possible true
positive link of it before graph. Extra radius two coarse cells
covers boundary face links and straight root transport. The
complete original three-grid decoder further adds actual repair,
relative forest, column and own-window dependencies. -/
def firstActualPostBoxSupport432(s:SupRec):SupRec:=
  let raw:=firstAllBoxLinks432 (firstPostRawBoxSites432 N M L cutF cutN a (R+2))
  let mid:=firstAllBoxLinks432 (firstPostMIDBoxSites432 N M L a (R+2))
  let coarse:=firstAllBoxLinks432 (firstPostCoarseBoxSites432 M a (R+2))
  {s with reads:=s.reads++raw.toList.map (.raw)++mid.toList.map (.compatible)++
      mid.toList.map (.column)++coarse.toList.map (.coarse),
    guardRaw:=s.guardRaw∪raw,guardCoarse:=s.guardCoarse∪coarse,
    structural:=s.structural∪(firstPostCoarseBoxSites432 M a (R+2)).image toNativeSite}

section Values
variable {Z:Type}
variable (raw:Z→Config (N*2).val)(W X:Z→Config N.val)(Us:Z→Config M.val)
variable (U:Config M.val)(scale:ℝ)

def firstPostFaceProbeList432 {n:ℕ}[NeZero n](V:Z→Config n)(sites:Finset(Site n)):
    List (Z→ℝ):=
  (sites.toList.flatMap fun x=>(List.finRange 4).flatMap fun i=>(List.finRange 4).map fun j=>
    fun z=>chord (plaquetteGroup (V z) x i j)^2/scale^2)

def firstPostRelativeLinkProbeList432:
    List (Z→ℝ):=
  (firstAllBoxLinks432 (firstPostMIDBoxSites432 N M L a R)).toList.map
    fun e z=>chord (W z e*(X z e)⁻¹)^2/scale^2

/-- Actual native centered root and actual positive L-link MID
transport compared to the repaired coarse matrix. Originally the
common auxiliary tree is identity at those physical roots. -/
def firstPostRootTransportProbeList432:
    List (Z→ℝ):=
  (firstAllBoxLinks432 (firstPostCoarseBoxSites432 M a R)).toList.map fun e z=>
    chord (signedTransport (X z) (actualCenteredRoot432 (n:=N.val) L (toNativeSite e.1))
      (List.replicate L (.inl e.2))*(Us z e)⁻¹)^2/scale^2

/-- True numerical probes on actual raw/W/X/repaired and external
physical fields. No second fit or independent random source. -/
def firstActualPostBoxProbeList432:List (Z→ℝ):=
  firstPostFaceProbeList432 scale raw (firstPostRawBoxSites432 N M L cutF cutN a R)++
  firstPostFaceProbeList432 scale W (firstPostMIDBoxSites432 N M L a R)++
  firstPostFaceProbeList432 scale X (firstPostMIDBoxSites432 N M L a R)++
  firstPostFaceProbeList432 scale Us (firstPostCoarseBoxSites432 M a R)++
  firstPostFaceProbeList432 scale (fun _=>U) (firstPostCoarseBoxSites432 M a R)++
  firstPostRelativeLinkProbeList432 N M L a R W X scale++
  firstPostRootTransportProbeList432 N M L a R X Us scale

end Values

/-- For short path apply the complete box before determining
which true existing B owners overlap. Long path retains original
complete length-read support; no full large-distance box. -/
def firstPostBoxBeforeOwner432(short:Bool)(s:SupRec):SupRec:=
  if short then firstActualPostBoxSupport432 N M L cutF cutN a R s else s

end Step17Source.Occupied.Marked.OlderReferenceFirst
