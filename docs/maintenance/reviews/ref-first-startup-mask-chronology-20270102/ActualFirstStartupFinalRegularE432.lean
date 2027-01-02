import ActualFirstStartupGeneratedMaskTerms432
import ActualFirstMixedStartupDifference432

/-! Original regular E scalar entries on full physical raw
support and anchor. Refinement uses the genuine no-flag
physical good-support test; group equal source labels before
numbering. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Classical BigOperators
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Literal same raw F analytic remainder from common short
axial read roster; full original long F/C; or concrete
generated physical route/null/T0/cube term. -/
inductive ActualFirstMixedRegularPayload432 (N:ℕ+)[NeZero (N*2).val]
  | shortF (h:ActualFirstSignedChannel432)(origin x:Site (N*2).val)
      (J:HistTwo)(q:ActualOldTopKeptResidualKey432)
      (R:ActualRawTopAxialReadRoster432 origin (actualOldTopKeptResidualKeyReads432 x J q))
  | longInitial (k:ActualFirstStartupDifferenceKey432 N)
  | generated (g:ActualFirstGeneratedStartupTerm432 (N*2).val)

variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (row:ActualOrdinaryRowConstants)(topMID:ActualFlagshipWilsonTopFamily432)
variable (ζ:ℂ)(U:Config (N*2).val)

def actualFirstMixedRegularPayloadExponent432:
    ActualFirstMixedRegularPayload432 N→ℂ
  | .shortF h origin x J q R=>
      actualFirstRawFRegularRemainder432 row ζ
        (sourceConfig (N*2) cutF (actualFirstRawTopPullField432 N cutF cutN U h)) origin x J q R
  | .longInitial k=>
      actualFirstStartupDifferenceExponent432 N cutF cutN row topMID U ζ (fun _=>true) (fun _=>false) k
  | .generated g=>-ζ*(actualFirstGeneratedStartupValue432 U g:ℂ)

/-- Complete raw positive face roster incident on physical
site support X, not merely on stored edge subset. -/
def actualFirstRawSupportFaces432(X:Finset (Site (N*2).val)):Finset (OldPlaquetteIndex (N*2).val):=
  Finset.univ.filter (fun p=>p.2.1<p.2.2∧¬Disjoint X (actualOldPlaquetteCorners432 p))

def actualFirstRawSupportGoodMask432(t:ℝ)(X:Finset (Site (N*2).val)):
    Finset (ActualFirstStartupGoodTest432 (N*2).val t):=by
  classical
  exact (actualFirstRawSupportFaces432 N X).attach.image
    (fun p=>⟨p.val,(Finset.mem_filter.mp p.property).2.1,t,le_rfl⟩)

/-- On final all-support good mask, every inherited physical
test on its support follows by bound>=t. -/
theorem actualFirstRawSupportGoodImplies432(t:ℝ)(X:Finset (Site (N*2).val))
    (old:Finset (ActualFirstStartupGoodTest432 (N*2).val t))
    (hTouch:∀g∈old,g.face∈actualFirstRawSupportFaces432 N X)
    (hg:actualFirstStartupMaskGood432 U (actualFirstRawSupportGoodMask432 N t X)):
    actualFirstStartupMaskGood432 U old:=by
  intro g h
  let v:ActualFirstStartupGoodTest432 (N*2).val t:=⟨g.face,g.positive,t,le_rfl⟩
  have hv:v∈actualFirstRawSupportGoodMask432 N t X:=by
    apply Finset.mem_image.mpr
    exact ⟨⟨g.face,hTouch g h⟩,by simp,by rfl⟩
  exact (hg v hv).trans g.boundMin

/-- Original regular scalar key uses the actual physical
anchor and full registered site support before numbering. -/
abbrev ActualFirstRegularEPhysicalKey432 (N:ℕ+):=
  Site (N*2).val×Finset (Site (N*2).val)

structure ActualFirstMixedRegularEEntry432 (N:ℕ+)[NeZero (N*2).val](t:ℝ) where
  payload:ActualFirstMixedRegularPayload432 N
  key:ActualFirstRegularEPhysicalKey432 N
  anchorMem:key.1∈key.2
  inheritedMask:Finset (ActualFirstStartupGoodTest432 (N*2).val t)
  completeRead:Finset (Link (N*2).val)
  oldTouch:∀g∈inheritedMask,g.face∈actualFirstRawSupportFaces432 N key.2
  oldCorners:∀g∈inheritedMask,actualOldPlaquetteCorners432 g.face⊆key.2
  metadata:Finset (Site (N*2).val)
  metadataSubset:metadata⊆key.2
  readEndpoints:∀e∈completeRead,e.1∈key.2∧advance e.1 e.2∈key.2

variable {t:ℝ}
def actualFirstRegularEFullValue432(R:ActualFirstMixedRegularEEntry432 N t):ℂ:=
  actualFirstMixedRegularPayloadExponent432 N cutF cutN row topMID ζ U R.payload

def actualFirstRegularEFinalMask432(R:ActualFirstMixedRegularEEntry432 N t):
    Finset (ActualFirstStartupGoodTest432 (N*2).val t):=
  R.inheritedMask∪actualFirstRawSupportGoodMask432 N t R.key.2

theorem actualFirstRegularEFinalMaskEquiv432(R:ActualFirstMixedRegularEEntry432 N t):
    actualFirstStartupMaskGood432 U (actualFirstRegularEFinalMask432 N R)↔
      actualFirstStartupMaskGood432 U (actualFirstRawSupportGoodMask432 N t R.key.2):=by
  constructor
  · intro h
    exact actualFirstStartupMaskSubset432 U (Finset.subset_union_right) h
  · intro h
    have oldGood:=actualFirstRawSupportGoodImplies432 N U t R.key.2 R.inheritedMask R.oldTouch h
    intro g hg
    rcases Finset.mem_union.mp hg with hold|hnew
    · exact oldGood g hold
    · exact h g hnew

/-- Last physical root-support refinement; full inherited
term remains original attachment when good-X fails. -/
def actualFirstRegularEFinalAttachment432(R:ActualFirstMixedRegularEEntry432 N t):ℂ:=
  actualFirstStartupMaskAttachment432 U R.inheritedMask
    (actualFirstRegularEFinalMask432 N R)
    (fun U=>actualFirstMixedRegularPayloadExponent432 N cutF cutN row topMID ζ U R.payload)

variable {A:Type}(keep:Finset A)(data:A→ActualFirstMixedRegularEEntry432 N t)

/-- All original physical E keys represented by original
structural term keep. Equal physical anchor/support values
are grouped, not independently numbered per decomposition. -/
def actualFirstRegularEKeyRoster432:Finset (ActualFirstRegularEPhysicalKey432 N):=
  keep.image (fun a=>(data a).key)

def actualFirstRegularEGroupedValue432(k:ActualFirstRegularEPhysicalKey432 N):ℂ:=
  if actualFirstStartupMaskGood432 U (actualFirstRawSupportGoodMask432 N t k.2) then
    ∑a∈keep.filter (fun a=>(data a).key=k),
      actualFirstRegularEFullValue432 N cutF cutN row topMID ζ U (data a)
  else 0

/-- Actual complete physical read union of contributors;
original good support query halo remains separate. -/
def actualFirstRegularEGroupedReads432(k:ActualFirstRegularEPhysicalKey432 N):
    Finset (Link (N*2).val):=
  (keep.filter (fun a=>(data a).key=k)).biUnion (fun a=>(data a).completeRead)∪
    (actualFirstRawSupportFaces432 N k.2).biUnion (fun p=>(actualOldPlaquetteRead p).toFinset)

end Step17Source.Occupied.Marked
