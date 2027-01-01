import B7ActualOldOccupiedProtectedGraphPath432
import B7ActualOldOutputSclUnmaskedSelectedPath432
import B7ActualOldSymScalarSelectedFixedLabelIdentity432

/-! Original occupied scalar protected post coefficient. Same rooted
R,J,Log,Scl,Iin ledger and actual finite contour keep. Short
analytic and raw numerical fields differ; only structural relabel
is asserted. The true short scalar Scl removes raw masks. No β
or extra exponential; separate wave insertion. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K arate:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)
variable (raw:Paper.GaugeField N)(p p':ActualOldHistoryLocated432 N M)
local notation "B" ω=>actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout raw p ω
local notation "B'" ω=>actualOldOccupiedSymHeldFromLocated432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout raw p' ω
local notation "C" ω=>actualOldSymHeldLegacyCarrier432 (B ω)
local notation "C'" ω=>actualOldSymHeldLegacyCarrier432 (B' ω)

/-- The full contour branch has the same actual geometric path
labels across the axial local germ. This is NOT numerical read
agreement (the fields differ intentionally). -/
def actualOldOccupiedPostContourKeyShape432
    (hF:p.cutX=p'.cutX)(hC:p.cutC=p'.cutC)(ω ω':ℂ):
    ActualOrdinaryCompressionLogKey (C ω)≃ActualOrdinaryCompressionLogKey (C' ω'):=by
  let x:=rX ∘ actualCenteredFineRead N s.L cutF
  let c:=rC ∘ actualCenteredCoarseRead M cutC
  let g:=Gin.incomingBank s p.X p.cutX x arate
  let g':=Gin.incomingBank s p'.X p.cutX x arate
  let uG:=Gin.incomingLiftIso s p.X p'.X p.cutX x x arate
  let u:=actualOldHistorySymCompressionResolventBetweenIso432 hs s p.X p'.X
    p.Ustar p'.Ustar p.cutX p.cutC η K arate x x c c g g' uG ω ω' 0 0
  exact Equiv.sigmaCongrRight (fun i=>by
    simpa [actualOldSymHeldLegacyCarrier432,actualOldOccupiedSymHeldFromLocated432,
      actualOldHistorySymContourExplicit432,hF,hC,g,g'] using u.shape i i)

variable (hF:p.cutX=p'.cutX)(hC:p.cutC=p'.cutC)(ω0 ω':ℂ)
local notation "e"=>actualOldOccupiedPostContourKeyShape432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout raw p p' hF hC ω0 ω'
variable (keep:Finset (ActualOrdinaryCompressionLogKey (C ω0)))

def actualOldOccupiedPostMappedKeep432:Finset (ActualOrdinaryCompressionLogKey (C' ω')):=
  keep.map e.toEmbedding

def actualOldOccupiedPostKeepShape432:
    keep≃actualOldOccupiedPostMappedKeep432 hs s cutF cutC η K arate
      rX rVs rC Gin Gout raw p p' hF hC ω0 ω' keep:=by
  classical
  exact
    {toFun:=fun q=>⟨e q.val,Finset.mem_map.mpr ⟨q.val,q.property,rfl⟩⟩
     invFun:=fun q=>⟨e.symm q.val,by
       obtain ⟨k,hk,he⟩:=Finset.mem_map.mp q.property
       simpa [←he] using hk⟩
     left_inv:=fun q=>Subtype.ext (e.symm_apply_apply q.val)
     right_inv:=fun q=>Subtype.ext (e.apply_symm_apply q.val)}

variable (gaugeIn gaugeOut:List ActualOrdinaryHistoryStep)(σin σout:ℝ)
variable (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
variable (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
variable (lo hi:ℝ)
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (Scl Scl':PathMatrix (Slot M) (Slot M))
variable (uCl:∀i j,Scl.Path i j≃Scl'.Path i j)
local notation "K'" => actualOldOccupiedPostMappedKeep432 hs s cutF cutC η K arate
  rX rVs rC Gin Gout raw p p' hF hC ω0 ω' keep
local notation "P"=>actualOldCumulativeScalarSelectedBank432 (fun (_:Unit)=>C ω0) s cutF cutC
  gaugeIn gaugeOut σin σout incIn Rin incOut Rout arate lo hi
  keepRi keepJi keepRo keepJo (fun _=>keep) (fun _=>Scl) ()
local notation "P'"=>actualOldCumulativeScalarSelectedBank432 (fun (_:Unit)=>C' ω') s cutF cutC
  gaugeIn gaugeOut σin σout incIn Rin incOut Rout arate lo hi
  keepRi keepJi keepRo keepJo (fun _=>K') (fun _=>Scl') ()

/-- Original rooted scalar sum shape. R,J,Iin share their actual
fixed source keeps, and the Scl shape must be the literal same
physical raw or unmasked selected path (refl for these banks).
The contour shape preserves the actual root. -/
def actualOldOccupiedPostScalarShape432(i j:Slot M):P.Path i j≃P'.Path i j:=by
  let u:=actualOldOccupiedPostKeepShape432 hs s cutF cutC η K arate rX rVs rC Gin Gout
    raw p p' hF hC ω0 ω' keep
  have hr:∀q:keep,(u q).val.1=q.val.1:=by intro q; rfl
  exact Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))
        (u.subtypeEquiv (fun q=>by rw [hr])))
      (uCl i j))
    (Equiv.refl _)

/-- The numerical scalar is reevaluated at the corresponding
actual geometric rooted label; no numerical equality of
raw and short branches asserted. -/
def actualOldOccupiedPostScalarAt432(i j:Slot M)(q:P.Path i j):ℂ:=
  P'.coef i j
    (actualOldOccupiedPostScalarShape432 hs s cutF cutC η K arate rX rVs rC Gin Gout
      raw p p' hF hC ω0 ω' keep gaugeIn gaugeOut σin σout incIn Rin incOut Rout lo hi
      keepRi keepJi keepRo keepJo Scl Scl' uCl i j q)

/-- Apply the one real original geometric profile to the whole
scalar coefficient. Raw already contains its internal native
masks; good is precisely the remaining original external
predicate, not an assumed additional factor. Short uses actual
unmasked analytic evaluation and no raw mask. -/
def actualOldOccupiedPostScalarProtected432
    (branch:ActualOldOccupiedPostBranch432)(outer hard:ℝ)(good:Bool)
    (raw short:ℂ):ℂ:=
  match branch with
  | .shortSuccess=>if outer=0 then 0 else (outer:ℂ)*short
  | _=>if good then if hard=0 then 0 else (hard:ℂ)*raw else 0

def actualOldOccupiedPostScalarWaveInsertion432
    (F:ℂ→ℂ)(ω:ℂ)(wave:Bool):ℂ:=
  if wave then F ω-F 0 else F 0

theorem actualOldOccupiedPostScalarWaveInsertionSum432(F:ℂ→ℂ)(ω:ℂ):
    actualOldOccupiedPostScalarWaveInsertion432 F ω false+
      actualOldOccupiedPostScalarWaveInsertion432 F ω true=F ω:=by
  simp [actualOldOccupiedPostScalarWaveInsertion432]
  ring

end
end Step17Source.Occupied.Marked
