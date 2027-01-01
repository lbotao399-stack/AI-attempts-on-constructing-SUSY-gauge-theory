import B7ActualOldOccupiedPulledGraphProtectedBank432
import B7ActualOldOutputSclUnmaskedSelectedPath432

/-! Actual original pulled scalar channel: same current raw/
axial located worker, actual raw pulled V for clipped Scl,
unmasked pulled axial V for short Scl, full R/J/Log/Scl/Iin
same shape and fixed original root/contour keep. One actual
complete H protection identity will use these scalar channels.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read J I R:Type}[Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "m"=>S.source.measured
local notation "Gin"=>actualOldMeasuredPhysicalStationaryCopy432 C.Gin
local notation "Gout"=>actualOldMeasuredPhysicalStationaryCopy432
  (m.template.measuredGraphData m.incOut)
variable (V:Config M.val)(p:(A.used→ℝ)→ActualOldHistoryLocated432 N M)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (anchor:Paper.Lattice M)(h:ActualStationaryHChannel)(ω0:ℂ)
local notation "s"=>C.spinStep
local notation "tf"=>actualOldOccupiedFineRootTranslation432 (N:=N) s anchor h
local notation "tc"=>actualOldProtectedPostRootTranslation432 anchor h
local notation "rX"=>C.readX∘actualCenteredFineRead N s.L C.cutF
local notation "rVs"=>readVs∘actualCenteredFineRead N s.L C.cutF
local notation "rC"=>C.readC∘actualCenteredCoarseRead M C.cutC
local notation "rXh"=>rX∘actualStationaryHPositiveRead h tf
local notation "rVsh"=>rVs∘actualStationaryHPositiveRead h tf
local notation "rCh"=>rC∘actualStationaryHPositiveRead h tc
local notation "pH" z=>actualOldOccupiedPullLocated432 s anchor h (p z)
local notation "Vh"=>actualOldOccupiedSignedRootCoarseField432 C.cutC anchor h V
local notation "ah" z=>actualOldOccupiedSignedRootHeldRelative432 s C.cutF anchor h A z
local notation "raw" z=>actualNativeFieldToPaper N C.cutF (A.rawNative z)
local notation "B" z q w=>actualOldSymHeldLegacyCarrier432
  (actualOldOccupiedHeldCenteredRead432 C.spinHs s C.η C.K C.a rXh rVsh rCh Gin Gout (raw z) q w)

/-- True contour label shape between arbitrary two actual
pulled located fields of SAME centered cuts/history. Root
and ordered internal compression path remain unchanged. -/
def actualOldOccupiedPulledContourKeyShape432
    (z:A.used→ℝ)(q q':ActualOldHistoryLocated432 N M)
    (hf:q.cutX=q'.cutX)(hc:q.cutC=q'.cutC)(w w':ℂ):
    ActualOrdinaryCompressionLogKey (B z q w)≃ActualOrdinaryCompressionLogKey (B z q' w'):=by
  let g:=Gin.incomingBank s q.X q.cutX rXh C.a
  let g':=Gin.incomingBank s q'.X q'.cutX rXh C.a
  let uG:=Gin.incomingLiftIso s q.X q'.X q.cutX rXh rXh C.a
  let u:=actualOldHistorySymCompressionResolventBetweenIso432 C.spinHs s q.X q'.X
    q.Ustar q'.Ustar q.cutX q.cutC C.η C.K C.a rXh rXh rCh rCh g g' uG w w' 0 0
  exact Equiv.sigmaCongrRight (fun i=>by
    simpa [actualOldSymHeldLegacyCarrier432,actualOldOccupiedHeldCenteredRead432,
      actualOldHistorySymContourExplicit432,hf,hc,g,g'] using u.shape i i)

variable (keep:Finset (ActualOrdinaryCompressionLogKey (B 0 (pH 0) ω0)))
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey m.incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey m.incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (v:ActualPhysicalRowScalars)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (SclKeep:Finset (ActualOldOutputSclKey432 M))
variable (SclWeight:ActualOldOutputSclKey432 M→ℝ)(hw:∀k,0≤SclWeight k)
local notation "Scl0"=>actualOldOutputSclSelectedPath432 S meshes Vh v X3 X4 SclKeep SclWeight hw

local notation "P0"=>actualOldCumulativeScalarSelectedBank432 (fun (_:Unit)=>B 0 (pH 0) ω0)
  s C.cutF C.cutC C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo (fun _=>keep) (fun _=>Scl0) ()

variable (hf:∀z,(pH 0).cutX=(pH z).cutX)(hc:∀z,(pH 0).cutC=(pH z).cutC)
variable (z:A.used→ℝ)(q:ActualOldHistoryLocated432 N M)
variable (hF:(pH 0).cutX=q.cutX)(hC:(pH 0).cutC=q.cutC)(w:ℂ)
local notation "e"=>actualOldOccupiedPulledContourKeyShape432 A S p readVs anchor h
  z (pH 0) q hF hC ω0 w

/-- The actual old anchor contour shape is independent of the
raw field stored for ledger, because actual contour bank uses
only located physical fields. Direct image of fixed keep. -/
def actualOldOccupiedPulledScalarMappedKeep432:
    Finset (ActualOrdinaryCompressionLogKey (B z q w)):=
  keep.map e.toEmbedding

local notation "K'"=>actualOldOccupiedPulledScalarMappedKeep432 A S p readVs anchor h ω0 keep z q hF hC w
variable (Scl':PathMatrix (Slot M) (Slot M))
local notation "P'"=>actualOldCumulativeScalarSelectedBank432 (fun (_:Unit)=>B z q w)
  s C.cutF C.cutC C.gaugeHs m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo (fun _=>K') (fun _=>Scl') ()
variable (uCl:∀i j,Scl0.Path i j≃Scl'.Path i j)

/-- Exact R/J/Log/Scl/Iin sum label shape, preserving true
root and fixed original contour anchor. No numerical
equality asserted on unrelated pulled/axial fields. -/
def actualOldOccupiedPulledScalarShape432(i j:Slot M):P0.Path i j≃P'.Path i j:=by
  let u:keep≃K':=
    {toFun:=fun x=>⟨e x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
     invFun:=fun x=>⟨e.symm x.val,by
       obtain ⟨k,hk,he⟩:=Finset.mem_map.mp x.property
       simpa [←he] using hk⟩
     left_inv:=fun x=>Subtype.ext (e.symm_apply_apply x.val)
     right_inv:=fun x=>Subtype.ext (e.apply_symm_apply x.val)}
  have hr:∀x:keep,(u x).val.1=x.val.1:=by intro x;rfl
  exact Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))
        (u.subtypeEquiv (fun x=>by rw [hr])))
      (uCl i j)) (Equiv.refl _)

def actualOldOccupiedPulledScalarAt432(i j:Slot M)(x:P0.Path i j):ℂ:=
  P'.coef i j
    (actualOldOccupiedPulledScalarShape432 A S V p readVs anchor h ω0 keep
      keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw
      z q hF hC w Scl' uCl i j x)

variable (reg:∀i j,P0.Path i j→ActualOldOccupiedPostPhysicalGeometry432 N M)
variable (χout:ℝ→ℝ)(rout tIn:ℝ)(χhard:Link N.val→ℝ→ℝ)

/-- One actual signed pulled channel root coefficient. reg
is fixed base geometry and uses original complete common
symmetric remote decision; profile args in true pulled
physical chart. No new numeric Scl callback or β. -/
def actualOldOccupiedPulledScalarProtectedAt432
    (ω:ℂ)(x:A.used→ℝ)(i j:Slot M)(k:P0.Path i j):ℂ:=
  let H:=reg i j k
  match actualOldOccupiedPostBranch432 H.cut H.len H.remote with
  | .shortSuccess=>
    let out:=actualOldOccupiedOuterProduct432 H.hull s.L Vh (ah x) H.args χout rout
    if out=0 then 0 else
      let pA:=actualOldOccupiedPulledAxialLocated432 A s C.cutF C.cutC V p anchor h H.hull x
      let SclA:=actualOldOutputSclUnmaskedSelectedPath432 S meshes
        (actualOldOccupiedAxialFilledCoarse432 H.hull Vh) v X3 X4 SclKeep SclWeight hw
      (out:ℂ)*actualOldOccupiedPulledScalarAt432 A S V p readVs anchor h ω0 keep
        keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw
        x pA (hf x) (hc x) ω SclA (fun _ _=>Equiv.refl _) i j k
  | _=>
    let good:=actualOldOccupiedIncomingGood432
      (actualOldOccupiedSignedRootFineField432 s C.cutF anchor h (A.rawNative x)) tIn H.remainingGood
    let hard:=∏e∈H.hard,χhard e (Real.sqrt (∑c:Fin 3,(ah x (e,c))^2))
    if good then if hard=0 then 0 else
      (hard:ℂ)*actualOldOccupiedPulledScalarAt432 A S V p readVs anchor h ω0 keep
        keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw
        x (pH x) (hf x) (hc x) ω Scl0 (fun _ _=>Equiv.refl _) i j k
    else 0

def actualOldOccupiedPulledScalarProtectedBank432(ω:ℂ)(x:A.used→ℝ):
    PathMatrix (Slot M) (Slot M):=
  {P0 with coef:=actualOldOccupiedPulledScalarProtectedAt432 A S V p readVs anchor h ω0 keep
    keepRi keepJi keepRo keepJo meshes v X3 X4 SclKeep SclWeight hw hf hc reg
    χout rout tIn χhard ω x}

end
end Step17Source.Occupied.Marked
