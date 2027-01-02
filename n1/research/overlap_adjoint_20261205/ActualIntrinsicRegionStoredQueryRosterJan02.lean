import ActualExplicitMasterRegionChoicesJan02
import ActualExplicitSelectedScalarRootRebindJan02
import ActualCorrectedRegionGuardPacketJan02

/-! True stored hybrid query operand roster, NOT a reverse
interpretation of the final raw physical repair-read list.
Re-evaluate only existing path-read metadata on the same
original selected finite shape, with ordinary field-read
decoders empty and the query decoder a single distinct
stored physical token. Original numerical fields and path
choices remain unchanged; this shadow is never evaluated
as a coefficient or as a tag likelihood. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "Stored"=>ActualMidStoredLink432 N
variable (regionCutF:Paper.Lattice N)

/-- Literal marker for ONLY the original physical query
operand, on its existing region-cut coordinate. There is no
ordinary repair raw operand in this shadow read map. -/
def actualIntrinsicStoredQueryOnlyJan02(e:Stored):List Read:=
  [.raw ((siteEquiv N regionCutF).symm e.1,e.2)]

def actualIntrinsicStoredQueryDecodeJan02:Read→Option Stored
  | .raw e=>some (siteEquiv N regionCutF e.1,e.2)
  | _=>none

theorem actualIntrinsicStoredQueryRoundtripJan02(e:Stored):
    (actualIntrinsicStoredQueryOnlyJan02 (M:=M) regionCutF e).filterMap
      (actualIntrinsicStoredQueryDecodeJan02 regionCutF)=[e]:=by
  simp [actualIntrinsicStoredQueryOnlyJan02,actualIntrinsicStoredQueryDecodeJan02]

section Word
variable {Key I:Type}{q:ℕ}[Fintype I][Nonempty I][DecidableEq I]
local notation "FS"=>XuGap.ActualFiniteSU2OverlapU01.Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
variable (Fmaster Vmaster:Paper.GaugeField N)
variable (regionOf:Stored→Option (Fin q))
variable (readF readVs query:Stored→List Read)(j:Fin q)
variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
local notation "R0"=> (fun (_:Stored)=>[]:Stored→List Read)
local notation "Q0"=> actualIntrinsicStoredQueryOnlyJan02 (M:=M) regionCutF

/-- The original literal actual same newest/older path
shape, finite keep, bare and dressed choice records; only
read metadata is specialized. Ignore original guard reads
here because the owner-boundary query is retained by its
own actual structural source, not hidden as a hybrid
field operand. Both original endpoint read lists are
still traversed by the original region word receiver. -/
def actualIntrinsicRegionQueryShadowSelectionJan02:
    ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf R0 R0 Q0 j where
  sKeep:=d.sKeep
  gKeep:=d.gKeep
  terms:=d.terms
  guard:=[]
  choices:=d.choices

/-- Exact original ordered query operand traversal, including
deleted raw letters, both newest/older endpoints, ad branches,
conjugation and tail. Repetitions stay ordered until typed
seed union; no numerical zero or shape filter. -/
def actualIntrinsicRegionWordStoredQueriesJan02(i:Fin d.choices.length):List Stored:=
  (actualExplicitMasterRegionReadJan02 T prior Fmaster Vmaster regionOf R0 R0 Q0 j
    (actualIntrinsicRegionQueryShadowSelectionJan02 regionCutF T prior Fmaster Vmaster
      regionOf readF readVs query j d) i).filterMap
      (actualIntrinsicStoredQueryDecodeJan02 regionCutF)

end Word

section Scalar
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Paper.ActualAuthorGeneratedExteriorRead432
variable (B:ActualStationaryScalarTensor N)
variable (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))
variable (a:ℝ)(gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable {q:ℕ}(Fσ Vstar:Paper.GaugeField N)(regionOf:Stored→Option (Fin q))
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "RP"=>regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf
local notation "R0"=> (fun (_:Stored)=>[]:Stored→List Read)
local notation "Q0"=> actualIntrinsicStoredQueryOnlyJan02 (M:=M) regionCutF
/-- Actual regional closed scalar path carries its original
centered rOld shift inside regionalClosedScalarReads.
The query-only decoder is applied after this exact shift,
as in both original regional I endpoints. Base scalar
paths are handled separately by their original nonregional
source; no manufactured regional pad event. -/
def actualIntrinsicRegionalScalarStoredQueriesJan02(i k:PS)(p:RP.Path i k):List Stored:=
  (regionalClosedScalarReads B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf
    R0 R0 Q0 i k p).filterMap (actualIntrinsicStoredQueryDecodeJan02 regionCutF)

end Scalar

variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L b:ℕ)
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)

/-- Exact typed region pad membership queries for the actual
stored operand list. The original query tests membership
of every potential typed seed, including absent labels.
No recursive closure of the newly registered support. -/
def actualIntrinsicRegionStoredSeedQueriesJan02(es:List Stored):Finset RawSeed:=by
  classical
  exact es.toFinset.biUnion
    (actualCorrectedPadSeedQueryJan02 X L regionCutF b (id:NativeSite M.val→NativeSite M.val))

theorem actualIntrinsicRegionStoredSeedQueriesMemJan02(es:List Stored)(s:RawSeed):
    s∈actualIntrinsicRegionStoredSeedQueriesJan02 regionCutF X L b es↔
    ∃e∈es,s∈actualCorrectedPadSeedQueryJan02 X L regionCutF b (id:NativeSite M.val→NativeSite M.val) e:=by
  classical
  simp [actualIntrinsicRegionStoredSeedQueriesJan02]

end
end Step17Source.Occupied.Marked
