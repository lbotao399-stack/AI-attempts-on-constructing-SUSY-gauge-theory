import ActualIntrinsicRegionStoredQueryRosterJan02
import ActualOriginalMaskedOneSiteBanksJan02
import ActualExplicitStationaryMeasuredChronologyJan02
import ActualExplicitAbsoluteAssignmentLabelsJan02
import ActualOriginalMeasuredSymmetricGraphJan02
import ActualCorrectedRegionGuardPacketJan02

/-! The corrected fine compatible field reads an original
assignment predicate at EVERY actual completeFineRead
forest/path link, in addition to raw values and the
conditional repaired value. The assignment predicate is
literal declared padded membership, not a free callback,
raw numerical test, or regionOf on only the outer link.

Expose exact site-only graph metadata, actual typed seed
membership queries and separate RAW held Bad(V) reads.
For exact source provenance use a shadow read decoder which
emits assignment markers ONLY, leaving all numeric raw,
repaired, incoming, raw-column and coarse reads empty.
Path fields/shape/selected keep and original numerical
coefficients remain untouched. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualCommonTreeGauge851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
local notation "Stored"=>ActualMidStoredLink432 N
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(regionCutF:Paper.Lattice N)(b:ℕ)
variable [LinearOrder Y]

/-- Native physical input link, in exactly the centered
region-cut coordinate used by the actual declared pad. -/
def actualIntrinsicAssignmentStoredJan02(e:Link N.val):Stored:=
  (siteEquiv N regionCutF e.1,e.2)
def actualIntrinsicAssignmentSeedQueryJan02(e:Link N.val):Finset RawSeed:=
  actualCorrectedPadSeedQueryJan02 Xseed L regionCutF b id
    (actualIntrinsicAssignmentStoredJan02 regionCutF e)

def actualIntrinsicAssignmentSiteReadsJan02(e:Link N.val):List Read:=
  actualRegionStoredPadQuerySiteReadsJan02 Xseed L regionCutF b
    (actualIntrinsicAssignmentStoredJan02 regionCutF e)

def actualIntrinsicAssignmentHeldJan02(e:Link N.val):Finset (Link M.val):=
  actualRegionQueryHeldJan02
    (actualIntrinsicAssignmentSeedQueryJan02 Xseed L regionCutF b e)

variable (Sf Sf':Finset (RegisteredFace N.val))(Sn Sn':Finset (RegisteredBond M.val))
variable (Bad Bad':Finset Y)

/-- The actual same native assigned set, derived from the
literal selected pad union (including actual output Bad). -/
def actualIntrinsicAssignedFromPadJan02(Sf:Finset (RegisteredFace N.val))
    (Sn:Finset (RegisteredBond M.val))(Bad:Finset Y):Finset (Link N.val):=by
  classical
  exact Finset.univ.filter fun e=>actualIntrinsicAssignmentStoredJan02 regionCutF e∈
    actualCorrectedSelectedDeclaredUnionJan02 Xseed L regionCutF b id Sf Sn Bad

theorem actualIntrinsicAssignedPadMembershipReplayJan02(e:Link N.val)
    (h:∀s∈actualIntrinsicAssignmentSeedQueryJan02 Xseed L regionCutF b e,
      s∈actualChosenSeeds Sf Sn Bad↔s∈actualChosenSeeds Sf' Sn' Bad'):
    e∈actualIntrinsicAssignedFromPadJan02 Xseed L regionCutF b Sf Sn Bad↔
    e∈actualIntrinsicAssignedFromPadJan02 Xseed L regionCutF b Sf' Sn' Bad':=by
  classical
  simp only [actualIntrinsicAssignedFromPadJan02,Finset.mem_filter,Finset.mem_univ,true_and]
  exact actualCorrectedPadMembershipReadJan02 Xseed L regionCutF b id Sf Sn Bad Sf' Sn' Bad'
    (actualIntrinsicAssignmentStoredJan02 regionCutF e) h

variable (F0:CommonForest N.val)

/-- Exact typed assignment metadata at one corrected-fine
source link, including EVERY original complete forest/path
operand regardless of actual assigned Boolean. -/
def actualIntrinsicCorrectedAssignmentSeedQueryJan02(e:Link N.val):Finset RawSeed:=
  (completeFineRead F0 e).biUnion
    (actualIntrinsicAssignmentSeedQueryJan02 Xseed L regionCutF b)

def actualIntrinsicCorrectedAssignmentHeldJan02(e:Link N.val):Finset (Link M.val):=
  (completeFineRead F0 e).biUnion (actualIntrinsicAssignmentHeldJan02 Xseed L regionCutF b)

theorem actualIntrinsicCorrectedAssignmentMembershipReplayJan02(e:Link N.val)
    (h:∀s∈actualIntrinsicCorrectedAssignmentSeedQueryJan02 Xseed L regionCutF b F0 e,
      s∈actualChosenSeeds Sf Sn Bad↔s∈actualChosenSeeds Sf' Sn' Bad'):
    ∀l∈completeFineRead F0 e,
      l∈actualIntrinsicAssignedFromPadJan02 Xseed L regionCutF b Sf Sn Bad↔
      l∈actualIntrinsicAssignedFromPadJan02 Xseed L regionCutF b Sf' Sn' Bad':=by
  intro l hl
  apply actualIntrinsicAssignedPadMembershipReplayJan02 Xseed L regionCutF b Sf Sf' Sn Sn' Bad Bad' l
  intro s hs
  exact h s (Finset.mem_biUnion.mpr ⟨l,hl,hs⟩)

/-- Query-only shadow marker in native physical coordinate.
No other field read callback emits a marker in this shadow. -/
def actualIntrinsicAssignmentMarkerJan02(e:Link N.val):List Read:=[.raw e]
def actualIntrinsicAssignmentMarkerDecodeJan02:Read→Option (Link N.val)
  | .raw e=>some e
  | _=>none

variable (assigned:Finset (Link N.val))
local notation "EF"=>(fun (_:Link N.val)=>[]:Link N.val→List Read)
local notation "EC"=>(fun (_:Link M.val)=>[]:Link M.val→List Read)

/-- The literal original correctedFineRead shadow traverses
the actual completeFineRead list and emits one assignment
marker per physical link. Conditional repaired and separate
coarse replica maps are empty here, never numerically zeroed. -/
def actualIntrinsicCorrectedAssignmentShadowReadJan02(e:Link N.val):List Read:=
  correctedFineRead N M L assigned F0 EF EF
    (actualIntrinsicAssignmentMarkerJan02 (M:=M)) EC e

theorem actualIntrinsicCorrectedAssignmentShadowExactJan02(e:Link N.val):
    (actualIntrinsicCorrectedAssignmentShadowReadJan02 (M:=M) L F0 assigned e).filterMap
      (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))=(completeFineRead F0 e).toList:=by
  classical
  unfold actualIntrinsicCorrectedAssignmentShadowReadJan02 correctedFineRead
  simp only [List.nil_append,List.append_nil,actualIntrinsicAssignmentMarkerJan02]
  have h (ls:List (Link N.val)):
      (ls.flatMap (fun l=>[ActualOldPhysicalRead432.raw l]++
        (if l∈assigned then [] else []))).filterMap
        (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))=ls:=by
    induction ls with
    | nil=>rfl
    | cons l ls ih=>by_cases hl:l∈assigned <;>
        simp [actualIntrinsicAssignmentMarkerDecodeJan02,hl,ih]
  simpa using h (completeFineRead F0 e).toList

/-- Actual typed assignment query aggregate from a true
shadow operand list. No reverse interpretation of raw
numeric/repair tokens in the ordinary read list. -/
def actualIntrinsicAssignmentOperandsSeedQueriesJan02(es:List (Link N.val)):Finset RawSeed:=by
  classical
  exact es.toFinset.biUnion (actualIntrinsicAssignmentSeedQueryJan02 Xseed L regionCutF b)

section Bank
variable {Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
variable (U Vf:Config N.val)(W:Config M.val)(d0:ℝ)(χ:ℝ→ℝ)(ω:ℂ)
/-- The actual original measured W / graph / contour path
bank with only assignment-query metadata. All actual fields,
assigned mask, original prior state, order and trial wave
remain literally the same. Use its read registries on the
same original finite path labels; never its own coefficient
as a replacement for a selected physical weight. -/
def actualIntrinsicAssignmentShadowMeasuredBankJan02:=
  actualExplicitMeasuredMaskedBank T prior U Vf W assigned F0 d0 χ
    EF EF (actualIntrinsicAssignmentMarkerJan02 (M:=M)) EF EF EC ω
variable (raw repaired assignment colRead incoming:Link N.val→List Read)
variable (coarse:Link M.val→List Read)
local notation "BM"=>actualExplicitMeasuredMaskedBank T prior U Vf W assigned F0 d0 χ
  raw repaired assignment colRead incoming coarse ω
local notation "SM"=>actualIntrinsicAssignmentShadowMeasuredBankJan02 (N:=N)(M:=M) F0 assigned
  T prior U Vf W d0 χ ω
variable (keep:ActualOldPrimitiveFiniteSelection432 N M BM.wick)

/-- The original actual identical finite W keep, with only
assignment-read metadata on the shadow. Reindex both banks
through the original physical native coarse/fine slot maps
before selecting O/C actual absolute path labels. -/
def actualIntrinsicAssignmentShadowResolvedWickJan02:ActualOldResolvedWick432 N M Read:=
  actualOldResolveWick432 N M T.common.spinStep.L T.common.cutF T.common.cutC SM.wick keep

local notation "W0"=>actualOldResolveWick432 N M T.common.spinStep.L T.common.cutF T.common.cutC BM.wick keep
local notation "Wshadow"=>actualIntrinsicAssignmentShadowResolvedWickJan02 F0 assigned T prior U Vf W d0 χ ω
  raw repaired assignment colRead incoming coarse keep
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "SO"=>actualOldResolvedOpen432 N M Wshadow
local notation "SC"=>actualOldResolvedPair432 N M Wshadow

/-- Original physical selected absolute O/C path assignment
is traversed on its same shadow label. Sent target remains
the same signed list-tagged physical input; accept contributes
no path read. Do not turn unrelated raw-column/source tokens
into assignment predicate operands. -/
def actualIntrinsicAssignmentShadowWickOperandsJan02
    (p:ActualExplicitAbsoluteSlotLabelJan02 OP CP):List (Link N.val):=
  (match p.2 with
   | .inl ⟨o,path⟩=>SO.reads p.1 o path
   | .inr (.inl ⟨j,path⟩)=>SC.reads p.1 j path
   | .inr (.inr _)=>[]).filterMap (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))

/-- Actual selected master graph path before the finite
subtype/cut transport. Its original kept path is used; no
new graph path is generated on the shadow. -/
def actualIntrinsicAssignmentShadowGraphOperandsJan02(i j:SpinSite M)
    (p:BM.graph.Path i j):List (Link N.val):=
  (SM.graph.reads i j p).filterMap (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))

/-- Original actual root contour read at its same zero-shape
reference label. For a raw-minus-flat log the actual flat
partner's own read source must also be replayed with the
same assignment-only callback; no assumption of equality
of independently chosen raw and flat labels. -/
def actualIntrinsicAssignmentShadowContourOperandsJan02(i j:SpinCompression N M)
    (p:(BM.contour.bank 0).Path i j):List (Link N.val):=
  ((SM.contour.bank 0).reads i j p).filterMap (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))

local notation "C"=>T.common
local notation "Fσ"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L W U Vf assigned F0 d0 χ)
local notation "f"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "rF"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (correctedFineRead N M C.gaugeStep.L assigned F0 raw repaired assignment coarse)
local notation "rFshadow"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (actualIntrinsicCorrectedAssignmentShadowReadJan02 (M:=M) C.gaugeStep.L F0 assigned)
local notation "Gin"=>explicitIncomingBank prior C.spinStep Fσ f rF C.a
local notation "GinShadow"=>explicitIncomingBank prior C.spinStep Fσ f rFshadow C.a
local notation "flat"=>ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep C.spinHs C.spinStep
  assigned F0 C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead coarse Gin ω
local notation "flatShadow"=>ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep C.spinHs C.spinStep
  assigned F0 C.cutF C.cutC C.η C.K C.a EF EF (actualIntrinsicAssignmentMarkerJan02 (M:=M))
  EF EC GinShadow ω

/-- Original exact same trial flat contour read shadow. It
retains the actual original path labels, including original
incoming shape kept under coefficient scale zero; no flat
read or original root is removed by numerical zero. -/
def actualIntrinsicAssignmentShadowFlatContourOperandsJan02(i j:SpinCompression N M)
    (p:(flat.bank 0).Path i j):List (Link N.val):=
  ((flatShadow.bank 0).reads i j p).filterMap (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))

/-- Original selected paired raw-minus-flat root log reads
both actual original paired shape paths, not one reused
list. The actual original pair map is supplied by the
existing contour pair constructor on this same source. -/
def actualIntrinsicAssignmentShadowPairedContourOperandsJan02(i:SpinCompression N M)
    (p:(BM.contour.bank 0).Path i i)
    (pair:∀i,(BM.contour.bank 0).Path i i≃(flat.bank 0).Path i i):List (Link N.val):=
  actualIntrinsicAssignmentShadowContourOperandsJan02 F0 assigned T prior U Vf W d0 χ ω
    raw repaired assignment colRead incoming coarse i i p++
  actualIntrinsicAssignmentShadowFlatContourOperandsJan02 F0 assigned T prior U Vf W d0 χ ω
    raw repaired assignment colRead coarse i i (pair i p)

section IncomingScalar
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Paper.ActualAuthorGeneratedExteriorRead432
variable (Rin:ActualStationaryScalarTensor N)
variable (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))(σ:ℝ)
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "oldF"=>centeredCoarseOfOriginal N C.cutF
  (maskFrozenFine C.gaugeStep.L W U Vf assigned F0 d0 χ)
local notation "oldReadShadow"=>coarseReadOfOriginal N C.cutF
  (actualIntrinsicCorrectedAssignmentShadowReadJan02 (M:=M) C.gaugeStep.L F0 assigned)
local notation "Ifine"=>explicitIBank Rin oldF keepR keepJ C.cutF 1 C.a C.gaugeHs σ
local notation "Iin"=>explicitScalarParentBank Ifine C.spinStep C.cutF C.cutC

/-- Actual original incoming R/J scalar-parent path reads
use the native-to-original older field coordinate map
(the original coarseReadOfOriginal here, not the centered
fine hybrid map). Other base scalar R/J outgoing or raw
coarse classical paths do not use this Fsigma assignment
source. -/
def actualIntrinsicAssignmentShadowIncomingScalarOperandsJan02(i j:PS)(p:Iin.Path i j):
    List (Link N.val):=
  (explicitScalarParentReads Ifine C.spinStep C.cutF C.cutC
    (explicitIReads Rin oldF oldReadShadow keepR keepJ C.cutF 1 C.a C.gaugeHs σ)
      i j p).filterMap (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))
end IncomingScalar
end Bank

section HybridAssignment
variable (cutF:Paper.Lattice N)
local notation "R0"=>(fun (_:Stored)=>[]:Stored→List Read)
local notation "Fassignment"=>fineReadOfOriginal N L cutF
  (actualIntrinsicCorrectedAssignmentShadowReadJan02 (M:=M) L F0 assigned)
variable {Key I:Type}{q0:ℕ}[Fintype I][Nonempty I][DecidableEq I]
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
variable (Fm Vm:Paper.GaugeField N)(regionOf:Stored→Option (Fin q0))
variable (readF readVs query:Stored→List Read)(j:Fin q0)
variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fm Vm regionOf readF readVs query j)

/-- Original selected word, but only the actual Fsigma-side
corrected fine source emits assignment markers. The repaired
hybrid endpoint uses R0; direct regionOf query is separately
registered by the primary region stored-query shadow.
Both newest/older endpoints and true region branch remain. -/
def actualIntrinsicHybridAssignmentShadowSelectionJan02:
    ActualExplicitMasterRegionSelectionsJan02 T prior Fm Vm regionOf Fassignment R0 R0 j where
  sKeep:=d.sKeep
  gKeep:=d.gKeep
  terms:=d.terms
  guard:=[]
  choices:=d.choices

def actualIntrinsicRegionWordAssignmentOperandsJan02(i:Fin d.choices.length):List (Link N.val):=
  (actualExplicitMasterRegionReadJan02 T prior Fm Vm regionOf Fassignment R0 R0 j
    (actualIntrinsicHybridAssignmentShadowSelectionJan02 L F0 assigned cutF T prior Fm Vm
      regionOf readF readVs query j d) i).filterMap
      (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))

end HybridAssignment

section ScalarAssignment
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Paper.ActualAuthorGeneratedExteriorRead432
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
local notation "R0"=>(fun (_:Stored)=>[]:Stored→List Read)
local notation "Fassignment"=>fineReadOfOriginal N L cutF
  (actualIntrinsicCorrectedAssignmentShadowReadJan02 (M:=M) L F0 assigned)
variable (B0:ActualStationaryScalarTensor N)
variable (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))
variable (a:ℝ)(gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
variable (s:ActualSmoothOccupiedStep)
variable {q0:ℕ}(Fσ Vstar:Paper.GaugeField N)(regionOf:Stored→Option (Fin q0))
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "RP"=>regionalClosedScalarBank B0 keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf
/-- Original regional I scalar includes the true Fsigma
assignment forest-read operands only on its actual hybrid
F side; original center shift and both endpoints retained. -/
def actualIntrinsicRegionalScalarAssignmentOperandsJan02(i k:PS)(p:RP.Path i k):List (Link N.val):=
  (regionalClosedScalarReads B0 keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf
    Fassignment R0 R0 i k p).filterMap (actualIntrinsicAssignmentMarkerDecodeJan02 (M:=M))
end ScalarAssignment

end
end Step17Source.Occupied.Marked
