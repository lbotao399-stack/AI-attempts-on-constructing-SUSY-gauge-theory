import ActualOriginalOneSitePrimitiveBridgeJan02
import ActualOccupiedPhysicalGraphAndLogBanks432

/-!
Exact coordinate/value interface for the actual native path generator:
single-site original fields, centered native root chart, actual translated
AP cut and complete original read records. The actual stationary Gin/Gout
are still source premises, not independent rows newly selected here.
No target doubled gauge law or fermionLinks pullback is introduced.
Strict native replay pending.
-/
noncomputable section
namespace Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualRepairCompatiblePair851

variable {Read : Type} (N M : ℕ+)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

def nativeRead (cut : Paper.Lattice N)
    (reads : Link N.val → List Read) (l : Paper.Lattice N × Fin 4) : List Read :=
  reads ((siteEquiv N cut).symm l.1,l.2)

@[simp] theorem nativeRead_round (cut : Paper.Lattice N)
    (reads : Link N.val → List Read) (x : Site N.val) (i : Fin 4) :
    nativeRead N cut reads (siteEquiv N cut x,i) = reads (x,i) := by
  simp [nativeRead]

def centeredFineOfOriginal (L : ℕ) (cut : Paper.Lattice N)
    (U : Config N.val) : Paper.GaugeField N :=
  actualCenteredFineField N L cut (paperConfig N cut U)
def centeredCoarseOfOriginal (cut : Paper.Lattice M)
    (U : Config M.val) : Paper.GaugeField M :=
  actualCenteredCoarseField M cut (paperConfig M cut U)

def fineReadOfOriginal (L : ℕ) (cut : Paper.Lattice N)
    (reads : Link N.val → List Read) (l : Paper.Lattice N × Fin 4) : List Read :=
  nativeRead N cut reads (actualCenteredFineRead N L cut l)
def coarseReadOfOriginal (cut : Paper.Lattice M)
    (reads : Link M.val → List Read) (l : Paper.Lattice M × Fin 4) : List Read :=
  nativeRead M cut reads (actualCenteredCoarseRead M cut l)

theorem centeredFine_read_round (L : ℕ) (cut : Paper.Lattice N)
    (reads : Link N.val → List Read) (x : Site N.val) (μ : Fin 4) :
    fineReadOfOriginal N L cut reads
      (actualCenteredFineCoord N L cut (siteEquiv N cut x),μ) = reads (x,μ) := by
  simp [fineReadOfOriginal, actualCenteredFineRead, actualCenteredFineCoord]

theorem centeredCoarse_read_round (cut : Paper.Lattice M)
    (reads : Link M.val → List Read) (x : Site M.val) (μ : Fin 4) :
    coarseReadOfOriginal M cut reads
      (actualCenteredCoarseCoord M cut (siteEquiv M cut x),μ) = reads (x,μ) := by
  simp [coarseReadOfOriginal, actualCenteredCoarseRead, actualCenteredCoarseCoord]

theorem centeredFine_link_round (L : ℕ) (cut : Paper.Lattice N)
    (U : Config N.val) (x : Site N.val) (μ : Fin 4) :
    centeredFineOfOriginal N L cut U
      (actualCenteredFineCoord N L cut (siteEquiv N cut x),μ) = paperLink (U (x,μ)) := by
  simp [centeredFineOfOriginal, actualCenteredFineField, actualCenteredFineCoord,
    paperConfig]

theorem centeredCoarse_link_round (cut : Paper.Lattice M)
    (U : Config M.val) (x : Site M.val) (μ : Fin 4) :
    centeredCoarseOfOriginal M cut U
      (actualCenteredCoarseCoord M cut (siteEquiv M cut x),μ) = paperLink (U (x,μ)) := by
  simp [centeredCoarseOfOriginal, actualCenteredCoarseField, actualCenteredCoarseCoord,
    paperConfig]

theorem actual_original_root (L : ℕ) (hL : 0<L) (hn : N.val=L*M.val)
    (cutF : Paper.Lattice N) (cutC : Paper.Lattice M) (x : Site M.val) :
    actualCenteredFineCoord N L cutF
      (siteEquiv N cutF (fineCenter L hL hn x)) =
      actualSmoothRoot L (actualCenteredCoarseCoord M cutC (siteEquiv M cutC x)) :=
  actualCenteredRootFromNative N M L hL hn cutF cutC x

structure OneSiteStepBank (N M : ℕ+) (Read : Type) where
  wick : ActualPhysicalWickPrimitiveBank N M Read
  graph : ActualCountableColorPath (SpinSite M) (SpinSite M) Read
  contour : ActualRootContourPathFamily (SpinCompression N M) Read

/-- True first original one-site source: original bare Wilson projection,
separate physical clipped raw column, compatible corrected fine
reference, and actual original coarse stationary graph. -/
def firstOneSiteBank (L : ℕ) (hL : 0<L)
    (Vf Vcolumn : Config N.val) (Ustar : Config M.val)
    (cutF : Paper.Lattice N) (cutC : Paper.Lattice M) (η K a : ℝ)
    (readF readColumn : Link N.val → List Read) (readC : Link M.val → List Read)
    (Gout : ActualCountableColorPath (SpinSite M) (SpinSite M) Read) (z : ℂ) :
    OneSiteStepBank N M Read :=
  let F := centeredFineOfOriginal N L cutF Vf
  let S := centeredFineOfOriginal N L cutF Vcolumn
  let U := centeredCoarseOfOriginal M cutC Ustar
  let f := actualCenteredFineCut N L cutF
  let c := actualCenteredCoarseCut M cutC
  let rF := fineReadOfOriginal N L cutF readF
  let rS := fineReadOfOriginal N L cutF readColumn
  let rC := coarseReadOfOriginal M cutC readC
  ⟨actualFirstPhysicalWickPrimitives L hL F S U f c η K a rF rS rC z,
   actualFirstPhysicalGraphBank L hL F S U f c η K a rF rS rC Gout z,
   actualFirstRootContourFamily L hL F S U f c η K a rF rS rC z⟩

/-- True ordinary original source: keep the actual prior stationary graph
Gin in the whole compressed ket and the corresponding actual outgoing row.
No raw-to-MID doubling or replacement of the original physical measure. -/
def ordinaryOneSiteBank (W L : ℕ) (hW : 0<W) (hL : 0<L)
    (Vf Vcolumn : Config N.val) (Ustar : Config M.val)
    (cutF : Paper.Lattice N) (cutC : Paper.Lattice M) (η K a : ℝ)
    (readF readColumn : Link N.val → List Read) (readC : Link M.val → List Read)
    (Gin : ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (Gout : ActualCountableColorPath (SpinSite M) (SpinSite M) Read) (z : ℂ) :
    OneSiteStepBank N M Read :=
  let F := centeredFineOfOriginal N L cutF Vf
  let S := centeredFineOfOriginal N L cutF Vcolumn
  let U := centeredCoarseOfOriginal M cutC Ustar
  let f := actualCenteredFineCut N L cutF
  let c := actualCenteredCoarseCut M cutC
  let rF := fineReadOfOriginal N L cutF readF
  let rS := fineReadOfOriginal N L cutF readColumn
  let rC := coarseReadOfOriginal M cutC readC
  ⟨actualOrdinaryPhysicalWickPrimitives W L hW hL F S U f c η K a rF rS rC Gin z,
   actualOrdinaryPhysicalGraphBank W L hW hL F S U f c η K a rF rS rC Gin Gout z,
   actualOrdinaryRootContourFamily W L hW hL F S U f c η K a rF rS rC Gin z⟩

end Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
end
#print axioms Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.centeredFine_read_round
#print axioms Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.centeredCoarse_read_round
#print axioms Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.actual_original_root
#print axioms Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.firstOneSiteBank
#print axioms Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02.ordinaryOneSiteBank
