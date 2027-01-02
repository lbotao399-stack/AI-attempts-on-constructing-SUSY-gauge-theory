import ActualFirstStationaryDirectUnitMetric432
import ActualFirstOutputSclSelectedPath432

/-! Same-law scalar generator reindex before numbering.
Explicit translation redundancy is not an independent draw.
Fresh support regroup representation; native candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.StationaryHav
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩

def firstScalarLiftMod (z:LiftVector):Paper.Lattice M:=fun i=>(z i:ZMod M.val)

/-- Pre-h raw anchor for a translated periodic Jcl key with
first lift u. The centered raw h is about zero, so t must be
pulled back by h^{-1}, not subtracted after applying h. -/
def firstRegroupRawPreAnchor (t:Paper.Lattice M)(h:SignedChannel)
    (o:Paper.Lattice M)(u:LiftVector):Paper.Lattice M:=
  o-firstScalarLiftMod u+physicalSpatialInv h (0:Paper.Lattice M) t

/-- Inverse for a fixed original raw key and chosen redundant
translation t. Preserve actual keep by mapping back first. -/
def firstRegroupJclPreAnchor (t:Paper.Lattice M)(h:SignedChannel)
    (x:Paper.Lattice M)(u:LiftVector):Paper.Lattice M:=
  x-physicalSpatialInv h (0:Paper.Lattice M) t+firstScalarLiftMod u

theorem firstRegroupRawJclInv (t:Paper.Lattice M)(h:SignedChannel)
    (x:Paper.Lattice M)(u:LiftVector):
    firstRegroupRawPreAnchor t h (firstRegroupJclPreAnchor t h x u) u=x:=by
  unfold firstRegroupRawPreAnchor firstRegroupJclPreAnchor
  abel

/-- Every complete original Jcl Fourier key splits into cd
diagonal and actual ordered ell u,r labels. This returns the
matching original raw Scl key; it does not make its keep true. -/
def firstRegroupRawEllKey (j:FirstDirectUnitHKey M)(r:HistTwo)(u:LiftVector):
    ActualOldOutputSclKey432 M :=
  let h:=j.2.1
  let o:=j.2.2.1
  let k:=j.2.2.2
  let x:=fromNativeSite (firstRegroupRawPreAnchor j.1 h o u)
  .inl (.inr (h,(x,r),(u,firstDirectPlaneFace k.first),
    (fun i=>u i+k.shift i,firstDirectPlaneFace k.second)))

/-- Direct cd arm exists only on the diagonal zero lift;
call on that coefficient. -/
def firstRegroupRawDirectKey (j:FirstDirectUnitHKey M):ActualOldOutputSclKey432 M :=
  .inl (.inl (j.2.1,(fromNativeSite
    (firstRegroupRawPreAnchor j.1 j.2.1 j.2.2.1 (0:LiftVector)),
    firstDirectPlaneFace j.2.2.2.first)))

def firstRegroupMatchedFactor (a b:Bool)(A B:ℂ):ℂ :=
  (if a then A else 0)-(if b then B else 0)

theorem firstRegroupMatchedFactorCases (a b:Bool)(A B:ℂ):
    firstRegroupMatchedFactor a b A B =
    (if a&&b then A-B else 0)+(if a&&(!b) then A else 0)-
      (if (!a)&&b then B else 0):=by
  cases a <;> cases b <;> simp [firstRegroupMatchedFactor]

end Step17Source.Occupied.Marked.OlderReferenceFirst
