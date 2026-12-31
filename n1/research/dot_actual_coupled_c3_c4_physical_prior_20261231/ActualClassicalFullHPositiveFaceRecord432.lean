import ActualOrdinaryClassicalC3LeadingForce432
import ActualStationaryMomentInvariant432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativePathEdit948
open scoped Classical BigOperators Matrix
variable {N:ℕ+}

/-- Literal signed step map for the full classical H channel.
The physical stored predecessor is determined later from the
transformed path, not a separately rotated parent. -/
def actualClassicalHStep432 (h:ActualStationaryHChannel):Step→Step
  | .inl i=>if h.2 i then .inl (h.1 i) else .inr (h.1 i)
  | .inr i=>if h.2 i then .inr (h.1 i) else .inl (h.1 i)

def actualClassicalPositiveFace432 (p:ActualStationaryPlane):List Step:=
  [.inl p.val.1,.inl p.val.2,.inr p.val.1,.inr p.val.2]

def actualClassicalNegativeFace432 (p:ActualStationaryPlane):List Step:=
  [.inl p.val.2,.inl p.val.1,.inr p.val.2,.inr p.val.1]

theorem actualClassicalNegativeFace_reverse432 (p:ActualStationaryPlane):
    actualClassicalNegativeFace432 p=reverseGaugeRoute (actualClassicalPositiveFace432 p):=by
  simp [actualClassicalNegativeFace432,actualClassicalPositiveFace432,
    reverseGaugeRoute,reverseStep]

def actualClassicalHMappedFace432 (h:ActualStationaryHChannel)
    (p:ActualStationaryPlane):List Step:=
  (actualClassicalPositiveFace432 p).map (actualClassicalHStep432 h)

/-- Reach the physical positive lower corner along the SAME
transformed elementary loop: 0,1,2,3 traversals for ++,-+,--,+-. -/
def actualClassicalHFacePrefixLength432 (h:ActualStationaryHChannel)
    (p:ActualStationaryPlane):ℕ:=
  if h.2 p.val.1 then
    if h.2 p.val.2 then 0 else 3
  else if h.2 p.val.2 then 1 else 2

def actualClassicalHFacePrefix432 (h:ActualStationaryHChannel)
    (p:ActualStationaryPlane):List Step:=
  (actualClassicalHMappedFace432 h p).take (actualClassicalHFacePrefixLength432 h p)

def actualClassicalHFaceSuffix432 (h:ActualStationaryHChannel)
    (p:ActualStationaryPlane):List Step:=
  (actualClassicalHMappedFace432 h p).drop (actualClassicalHFacePrefixLength432 h p)

theorem actualClassicalHFaceSplit432 (h:ActualStationaryHChannel)(p:ActualStationaryPlane):
    actualClassicalHFacePrefix432 h p++actualClassicalHFaceSuffix432 h p=
      actualClassicalHMappedFace432 h p:=by
  exact List.take_append_drop _ _

def actualClassicalHFacePositive432 (h:ActualStationaryHChannel)
    (p:ActualStationaryPlane):Prop:=
  if h.2 p.val.1=h.2 p.val.2 then h.1 p.val.1<h.1 p.val.2
  else h.1 p.val.2<h.1 p.val.1

def actualClassicalHFaceSign432 (h:ActualStationaryHChannel)
    (p:ActualStationaryPlane):ℝ:=
  if actualClassicalHFacePositive432 h p then 1 else -1

/-- Exact cyclic rotation of the actual transformed face to
the positive lower corner. All inverse cases use the reversed
positive orientation; no new shortest path. -/
theorem actualClassicalHFaceCycle432 (h:ActualStationaryHChannel)(p:ActualStationaryPlane):
    actualClassicalHFaceSuffix432 h p++actualClassicalHFacePrefix432 h p=
      if actualClassicalHFacePositive432 h p then
        actualClassicalPositiveFace432 (actualStationaryPlaneMap h.1 p)
      else actualClassicalNegativeFace432 (actualStationaryPlaneMap h.1 p):=by
  have hne:h.1 p.val.1≠h.1 p.val.2:=
    fun he=>ne_of_lt p.property (h.1.injective he)
  by_cases ho:h.1 p.val.1<h.1 p.val.2
  · have hnot:¬h.1 p.val.2<h.1 p.val.1:=not_lt_of_ge ho.le
    cases hs:h.2 p.val.1 <;> cases ht:h.2 p.val.2 <;>
      simp [actualClassicalHFaceSuffix432,actualClassicalHFacePrefix432,
        actualClassicalHFacePrefixLength432,actualClassicalHMappedFace432,
        actualClassicalPositiveFace432,actualClassicalNegativeFace432,
        actualClassicalHStep432,actualClassicalHFacePositive432,
        actualStationaryPlaneMap,hs,ht,ho,hnot]
  · have hrev:h.1 p.val.2<h.1 p.val.1:=
      lt_of_le_of_ne (le_of_not_gt ho) (Ne.symm hne)
    cases hs:h.2 p.val.1 <;> cases ht:h.2 p.val.2 <;>
      simp [actualClassicalHFaceSuffix432,actualClassicalHFacePrefix432,
        actualClassicalHFacePrefixLength432,actualClassicalHMappedFace432,
        actualClassicalPositiveFace432,actualClassicalNegativeFace432,
        actualClassicalHStep432,actualClassicalHFacePositive432,
        actualStationaryPlaneMap,hs,ht,ho,hrev]

/-- Full actual nonlinear change to a positive-face C3 record.
The original common translation root is already in r; this
averages H exactly once. The extra prefix at each face must
remain in the next actual quartic transport derivative. -/
def actualClassicalC3HRecord432 (h:ActualStationaryHChannel)
    (r:ActualOrdinaryClassicalC3Record N):ActualOrdinaryClassicalC3Record N where
  root:=actualStationaryHSpatial h 0 r.root
  route j:=(r.route j).map (actualClassicalHStep432 h)++actualClassicalHFacePrefix432 h (r.plane j)
  plane j:=actualStationaryPlaneMap h.1 (r.plane j)
  coeff:=r.coeff*(∏ j:Fin 3,actualClassicalHFaceSign432 h (r.plane j))/
    (Fintype.card ActualStationaryHChannel:ℝ)
  tint:=r.tint

def actualClassicalC4HRecord432 (h:ActualStationaryHChannel)
    (r:ActualOrdinaryClassicalC4Record N):ActualOrdinaryClassicalC4Record N where
  root:=actualStationaryHSpatial h 0 r.root
  route j:=(r.route j).map (actualClassicalHStep432 h)++actualClassicalHFacePrefix432 h (r.plane j)
  plane j:=actualStationaryPlaneMap h.1 (r.plane j)
  coeff:=r.coeff*(∏ j:Fin 4,actualClassicalHFaceSign432 h (r.plane j))/
    (Fintype.card ActualStationaryHChannel:ℝ)
  tint:=r.tint

/-- Every complete original record and channel kept, even if two
transformed records have the same coefficient or physical path.
Do not apply it again to an already full H-averaged bank. -/
def actualClassicalC3HRecordBank432 {Key:Type}
    (r:Key→ActualOrdinaryClassicalC3Record N):
    Key×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record N:=
  fun p=>actualClassicalC3HRecord432 p.2 (r p.1)

def actualClassicalC4HRecordBank432 {Key:Type}
    (r:Key→ActualOrdinaryClassicalC4Record N):
    Key×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record N:=
  fun p=>actualClassicalC4HRecord432 p.2 (r p.1)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualClassicalHFaceSplit432
#print axioms Step17Source.Occupied.Marked.actualClassicalHFaceCycle432
