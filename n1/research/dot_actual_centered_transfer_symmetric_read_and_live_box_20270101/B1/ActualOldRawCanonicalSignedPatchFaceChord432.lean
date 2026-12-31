import ActualOldRawCanonicalSignedBondGeometry432
import ActualOldSignedNativeGroupFaceRead432
import ActualOldRegisteredCutSupport432

/-! Literal canonical original raw patch face chord under
actual physical positive lower face reindex. The actual
stored face geometry receipt is the preceding four-corner
integer patch map and same native site endpoint source.
No numerical chord hypothesis. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
open scoped Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldOrderedRawFacePlane432(i j:Fin 4)(h:i<j):HistTwo:=
  ⟨{i,j},by simp [h.ne]⟩

theorem actualOldOrderedRawFacePlane_read432(i j:Fin 4)(h:i<j):
    orderedFaceAxis (actualOldOrderedRawFacePlane432 i j h) 0=i∧
    orderedFaceAxis (actualOldOrderedRawFacePlane432 i j h) 1=j:=by
  revert i j
  decide

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "Lift"=>(T.sites actualFirstIdentityChannel432).lift
variable (cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (P:I≃I)(hLift:∀i,Lift(P i)=actualStationaryHLift h (Lift i))
variable (hInj:Function.Injective Lift)
local notation "PF"=>actualOldSignedRawPatchFaceEquiv432 Lift P h hLift hInj

def actualOldRawSharedPatchPhysicalFace432(y:Site M.val)(f:ActualOldRawPatchFace432 Lift):
    RegisteredFace N.val:=
  (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift f.val.1)),
    actualOldOrderedRawFacePlane432 f.val.2.1 f.val.2.2 f.property.1)

/-- Complete actual patch face membership gives exactly
the true original sorted plane/lower stored physical face.
Use signed native center and integer lifted offsets; there
is no base-index inference from the numerical chord. -/
theorem actualOldRawSharedPatchPhysicalFaceMove432(y:Site M.val)(f:ActualOldRawPatchFace432 Lift):
    actualOldRawSharedPatchPhysicalFace432 T
      (actualOldSignedNativeOrientedStart432 cutC h y) (PF f)=
    actualOldSignedNativeFace432 cutF h (actualOldRawSharedPatchPhysicalFace432 T y f):=by
  apply Prod.ext
  · apply actualOldNativeSiteInjective432 (M:=N)
    let f0:=actualOldRawSharedPatchPhysicalFace432 T y f
    let y0:=fineCenter step.L step.hL hNM (actualOldSignedNativeOrientedStart432 cutC h y)
    have hbase:(PF f).val.1=actualOldSignedRawPatchFaceBase432 Lift P h f:=by
      unfold PF actualOldSignedRawPatchFaceEquiv432 actualOldSignedRawPatchFaceMove432
      split <;> rfl
    have hs:=actualOldSignedRawSharedMemberSite432 T cutC h P hLift y f.val.1
    have hb:=actualOldSignedRawPatchFaceBase_read432 Lift P h hLift f
    have hm:=actualOldSignedNativeFaceLowerRead432 cutF h f0
    have ha:=actualOldOrderedRawFacePlane_read432 f.val.2.1 f.val.2.2 f.property.1
    funext j
    have h1:=congrFun (actualOldCanonicalSiteNativeLift432 cutF y0 (Lift (PF f).val.1)) j
    rw [hbase,hb] at h1
    have h2:=congrFun (actualOldCanonicalSiteNativeLift432 cutF y0 (Lift(P f.val.1))) j
    rw [hLift] at h2
    have h3:=congrFun (congrArg toNativeSite hs) j
    rw [←h2] at h3
    have h4:=congrFun hm j
    simp only [actualOldSignedPhysicalFaceLower432,ha.1,ha.2,f0,actualOldRawSharedPatchPhysicalFace432] at h4
    rw [←actualOldNativeAPCoordPaper432 cutF] at h4
    simp only [actualOldRawSharedPatchPhysicalFace432,←h1,torusShift,Pi.sub_apply,
      actualOldRawPatchUnit432,Int.cast_sub,Int.cast_one,Int.cast_zero]
    by_cases hi:h.2 f.val.2.1 <;> by_cases hj:h.2 f.val.2.2 <;>
      simp [hi,hj,Paper.unitStep,actualOldSignedNativeOrientedStart432,←h3,
        actualOldNativeAPCoordPaper432,toNativeSite,←finEquiv_cast] at h4 ⊢ <;> abel
  · apply Subtype.ext
    have hi:=f.property.1
    by_cases hs:h.1 f.val.2.1<h.1 f.val.2.2 <;>
      simp [actualOldRawSharedPatchPhysicalFace432,PF,actualOldSignedRawPatchFaceEquiv432,
        actualOldSignedRawPatchFaceMove432,hs,actualOldSignedNativeFace432,
        actualOldSignedPlaneImage432,actualOldOrderedRawFacePlane432,Finset.insert_comm]

/-- This is an exact lower stored face receipt in native
physical space, NOT the oriented initial site. It follows
from the previous actual signed patch lower corner and
fineCenter/endpoint geometry; the explicit native
coordinate bridge may be proved separately. -/


theorem actualOldRawSharedPatchPhysicalChordMove432(U:Config N.val)(y:Site M.val)
    (f:ActualOldRawPatchFace432 Lift):
    chord (plaquetteGroup (actualOldOrdinarySignedNativeField432 N cutF U h)
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift f.val.1)))
      f.val.2.1 f.val.2.2)=
    chord (plaquetteGroup U
      (endSigned (fineCenter step.L step.hL hNM (actualOldSignedNativeOrientedStart432 cutC h y))
        (canonicalRoute (Lift(PF f).val.1)))
      (PF f).val.2.1 (PF f).val.2.2):=by
  have hc:=actualOldNativeRegisteredGroupChordSigned432 cutF h U
    (actualOldRawSharedPatchPhysicalFace432 T y f)
  rw [←actualOldRawSharedPatchPhysicalFaceMove432 T cutC h P hLift hInj y f] at hc
  simp [actualOldRawSharedPatchPhysicalFace432,actualOldOrderedRawFacePlane_read432] at hc
  exact hc

end
end Step17Source.Occupied.Marked
