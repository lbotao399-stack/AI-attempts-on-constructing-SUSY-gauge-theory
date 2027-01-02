import ActualOriginalMaskFrozenCommonFineJan02
import ActualOriginalOneSiteGeneratedBanksJan02

/-! Direct original fixed mask input to the actual centered one-site
physical generator. The independent fine compatible reference is
computed, not supplied. The raw physical column is computed separately
from the original raw links, same forest and same repaired coarse field.
Stationary graph rows remain their actual chronological source input.
Source candidate, pending native replay. -/
noncomputable section
namespace Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCommonTreeGauge851 XuGap.ActualOriginalMaskFrozenCommonFineJan02

variable {Read:Type}(N M:ℕ+)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- Actual complete possible queries for the corrected compatible link.
The original independent repair dependency buffers and fixed-mask
selector packets are retained before component separation. -/
def correctedFineRead (L:ℕ)(assigned:Finset (Link N.val))(F:CommonForest N.val)
    (raw repaired assignment : Link N.val→List Read)
    (coarse:Link M.val→List Read)(e:Link N.val):List Read :=
  (completeFineRead F e).toList.flatMap (fun l =>
    raw l ++ assignment l ++ (if l∈assigned then repaired l else [])) ++
  (replicaRead (m:=M.val) L e).toList.flatMap coarse

def maskedFirstOneSiteBank (L:ℕ)(hL:0<L)
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  firstOneSiteBank N M L hL
    (maskFrozenFine L W U V assigned F d0 χ)
    (rawColumn L W U F d0 χ) W cutF cutC η K a
    (correctedFineRead N M L assigned F raw repaired assignment coarse)
    colRead coarse Gout z

def maskedOrdinaryOneSiteBank (W0 L:ℕ)(hW:0<W0)(hL:0<L)
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  ordinaryOneSiteBank N M W0 L hW hL
    (maskFrozenFine L W U V assigned F d0 χ)
    (rawColumn L W U F d0 χ) W cutF cutC η K a
    (correctedFineRead N M L assigned F raw repaired assignment coarse)
    colRead coarse Gin Gout z

/-- Paired flat contour: exact same source shape/read roster, zero
incoming graph coefficients with their labels kept, identity gauge
links and zero wave. Never discard the prior graph labels at flat. -/
def maskedOrdinaryFlatContour (W0 L:ℕ)(hW:0<W0)(hL:0<L)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  actualOrdinaryRootContourFamily W0 L hW hL (fun _=>1) (fun _=>1) (fun _=>1)
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M cutC) η K a
    (fineReadOfOriginal N L cutF (correctedFineRead N M L assigned F raw repaired assignment coarse))
    (fineReadOfOriginal N L cutF colRead) (coarseReadOfOriginal M cutC coarse) (Gin.scale 0) 0

def maskedFirstFlatContour (L:ℕ)(hL:0<L)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read):
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  actualFirstRootContourFamily L hL (fun _=>1) (fun _=>1) (fun _=>1)
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M cutC) η K a
    (fineReadOfOriginal N L cutF (correctedFineRead N M L assigned F raw repaired assignment coarse))
    (fineReadOfOriginal N L cutF colRead) (coarseReadOfOriginal M cutC coarse) 0

end Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
end
#print axioms Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02.maskedFirstOneSiteBank
#print axioms Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02.maskedOrdinaryOneSiteBank
