import B7ActualOldOutputRawUnitSclSelectedPath432
import B7ActualOldNativeEllNumericalReadAgreement432
import ActualOldStationaryScalarPairPhysicalRead432

/-! Exact physical selected OLD output raw unit scalar read
agreement, for direct/clipped, full ordered lifted pair and
same actual canonical C3/C4. Actual held coarse V read set,
not repaired-coarse token closure. Same true chronological
mesh/record, selected mask support and scalar weight.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read J:Type}
  [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace M.val
local notation "K3"=>ActualClassicalC3CoverKey432 M×ActualStationaryHChannel
local notation "K4"=>ActualClassicalC4CoverKey432 M×ActualStationaryHChannel
local notation "K"=>ActualOldOutputSclKey432 M
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (V V':Config M.val)(v:ActualPhysicalRowScalars)
local notation "U"=>actualNativeFieldToPaper M C.cutC V
local notation "U'"=>actualNativeFieldToPaper M C.cutC V'
local notation "Fc"=>restrictActualRealMomentum (actualEllSymbol
  (actualOrdinaryPoleStep (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep)
  C.row.σout C.row.cdout C.row.outRoot)
variable (X3:K3→Finset (Paper.Lattice M))(X4:K4→Finset (Paper.Lattice M))
local notation "r3"=>actualOldOutputSclC3Record432 S meshes
local notation "r4"=>actualOldOutputSclC4Record432 S meshes

/-- Stored physical equality implies equality of the
actual signed native value, including inverse on the
negative branch. No arbitrary covariance of a matrix. -/
theorem actualOldOutputSclSignedValueReadEq432(h:H)(e:Link M.val)
    (he:V (actualOldOrdinarySignedNativeStored432 C.cutC h e)=
      V' (actualOldOrdinarySignedNativeStored432 C.cutC h e)):
    actualOldOrdinarySignedNativeField432 M C.cutC V h e=
      actualOldOrdinarySignedNativeField432 M C.cutC V' h e:=by
  rcases e with ⟨x,i⟩
  cases hs:h.2 i <;>
    simp [actualOldOrdinarySignedNativeField432,actualOldOrdinarySignedNativeStored432,
      sourceConfig,actualFirstSignedMidPullFieldAt432,actualNativeFieldToPaper,hs] at he ⊢
  all_goals rw [he]

theorem actualOldOutputSclPaperValueReadEq432(e:ActualStationaryLink M)
    (he:V ((siteEquiv M C.cutC).symm e.1,e.2)=V' ((siteEquiv M C.cutC).symm e.1,e.2)):
    U e=U' e:=by simp [actualNativeFieldToPaper,he]

/-- Complete actual based loop reads of a stored canonical
record. The original path read list includes every such
read; this is explicit registration, not numeric coincidence. -/
variable (h3:∀k:K3,∀j:Fin 3,∀e∈actualStationaryBasedReads (r3 k).root
    (actualFirstHardFineTopBased432 ((r3 k).route j) ((r3 k).plane j)),
    e∈actualClassicalC3ReadList (r3 k))
variable (h4:∀k:K4,∀j:Fin 4,∀e∈actualStationaryBasedReads (r4 k).root
    (actualFirstHardFineTopBased432 ((r4 k).route j) ((r4 k).plane j)),
    e∈actualClassicalC4ReadList (r4 k))

theorem actualOldOutputRawSclValueReadEq432(k:K)
    (hRead:∀e∈actualOldOutputSclRawPhysicalRead432 S meshes v X3 X4 k,V e=V' e):
    actualOldOutputSclValue432 S meshes V v X3 X4 k=
      actualOldOutputSclValue432 S meshes V' v X3 X4 k:=by
  rcases k with ((⟨h,p⟩|⟨h,p,q,r⟩)|(k|k))
  · have hg:=actualOldNativeEllFaceGroupReadEq432
      (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      (actualOldOrdinarySignedNativeField432 M C.cutC V' h) p
      (fun e he=>actualOldOutputSclSignedValueReadEq432 S V V' h e
        (hRead _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)))
    simp [actualOldOutputSclValue432,actualOldOutputSclDirect432,hg]
  · have hp:=actualOldNativeEllPairReadEq432
      (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      (actualOldOrdinarySignedNativeField432 M C.cutC V' h) Fc v.tc v.rsel p q r
      (fun e he=>actualOldOutputSclSignedValueReadEq432 S V V' h e
        (hRead _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)))
    simp [actualOldOutputSclValue432,hp]
  · have hgood:=actualTopGood_readAgreement432 U U' v.tc (X3 k)
      (fun e he=>actualOldOutputSclPaperValueReadEq432 S V V' e
        (hRead _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_right _ he,rfl⟩)))
    have hloop:∀j:Fin 3,∀c:Fin 3,
        actualStationaryBasedValue U (r3 k).root
          (actualFirstHardFineTopBased432 ((r3 k).route j) ((r3 k).plane j)) c=
        actualStationaryBasedValue U' (r3 k).root
          (actualFirstHardFineTopBased432 ((r3 k).route j) ((r3 k).plane j)) c:=by
      intro j c
      apply actualOldScalarBasedValuePhysicalRead432 (agree:=fun e=>e∈actualClassicalC3ReadList (r3 k)) U U'
        (fun e=>[e]) (by intro e he;exact actualOldOutputSclPaperValueReadEq432 S V V' e
          (hRead _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_left _ (List.mem_toFinset.mpr
            (by simpa using he e (by simp))),rfl⟩))))
      intro e he
      exact h3 k j e (by simpa using he)
    simp [actualOldOutputSclValue432,actualOrdinarySclC3Kept432,hgood,
      actualOrdinarySclC3Record432,hloop]
  · have hgood:=actualTopGood_readAgreement432 U U' v.tc (X4 k)
      (fun e he=>actualOldOutputSclPaperValueReadEq432 S V V' e
        (hRead _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_right _ he,rfl⟩)))
    have hloop:∀j:Fin 4,∀c:Fin 3,
        actualStationaryBasedValue U (r4 k).root
          (actualFirstHardFineTopBased432 ((r4 k).route j) ((r4 k).plane j)) c=
        actualStationaryBasedValue U' (r4 k).root
          (actualFirstHardFineTopBased432 ((r4 k).route j) ((r4 k).plane j)) c:=by
      intro j c
      apply actualOldScalarBasedValuePhysicalRead432 (agree:=fun e=>e∈actualClassicalC4ReadList (r4 k)) U U'
        (fun e=>[e]) (by intro e he;exact actualOldOutputSclPaperValueReadEq432 S V V' e
          (hRead _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_left _ (List.mem_toFinset.mpr
            (by simpa using he e (by simp))),rfl⟩))))
      intro e he
      exact h4 k j e (by simpa using he)
    simp [actualOldOutputSclValue432,actualOrdinarySclC4Kept432,hgood,
      actualOrdinarySclC4Record432,hloop]

variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)
theorem actualOldOutputRawSclPathReadEq432(i j:Slot M)
    (p:(actualOldOutputSclSelectedPath432 S meshes V v X3 X4 keep weight hw).Path i j)
    (hRead:∀e∈actualOldOutputSclRawPhysicalRead432 S meshes v X3 X4 p.val.val,V e=V' e):
    (actualOldOutputSclSelectedPath432 S meshes V v X3 X4 keep weight hw).coef i j p=
      (actualOldOutputSclSelectedPath432 S meshes V' v X3 X4 keep weight hw).coef i j p:=
  actualOldOutputRawSclValueReadEq432 S meshes V V' v X3 X4 h3 h4 p.val.val hRead

end
end Step17Source.Occupied.Marked
