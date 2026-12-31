import ActualOldRHSRepairReferenceBorel432
import ActualOldHistoryPhysicalStationary432
import ActualOldHistoryHeldFromRHSLiteral432
import ActualOldHistorySymmetricSameXExplicitWick432
import ActualOccupiedCenteredCellCoordinateChart432
import ActualOccupiedHeldPhysicalRepairPair432

/-! Direct literal old ordinary same-X numerical worker on the
original direct RHS ξ references. New cumulative history
constructor and full explicit countable path lift isos used
throughout, no unresolved older actualSmoothHistoryBank name.
Raw field kept separately. Trial flat wave baseline same ω;
internal flat subtraction of corrected free matrix still zero
wave with same contour, as original. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldHistoryPhysicalStationary432 N)(Gout:ActualOldHistoryPhysicalStationary432 M)

/-- One actual occupied stage, with actual raw fine V and
literal direct RHS repaired Vs/Us. All read maps use the original
centered displacement exactly once. -/
def actualOldHistorySymHeldFromRHS432
    (V Vs:Config N.val)(Us:Config M.val)
    (d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)(wave:ℂ):
    ActualOldHistoryHeldBundle432 N M Read:=
  let p:=actualOldHistoryLocateRHS432 s.L cutF cutC V Vs Us d0 χ forest
  let rX:=readX ∘ actualCenteredFineRead N s.L cutF
  let rVs:=readVs ∘ actualCenteredFineRead N s.L cutF
  let rC:=readC ∘ actualCenteredCoarseRead M cutC
  let g0:=Gin.incomingBank s p.X p.cutX rX a
  let g1:=Gout.bank p.Ustar p.cutC rC s.L a
  let W:=actualOldHistorySymSharpWickExplicit432 hs s p.X p.Vstar p.Ustar p.cutX p.cutC η K a
    rX rVs rC g0 wave
  let D:=actualOldHistorySymGraphExplicit432 hs s p.X p.Ustar p.cutX p.cutC η K a rX rC g0 g1 wave
  let L:=actualOldHistorySymContourExplicit432 hs s p.X p.Ustar p.cutX p.cutC η K a rX rC g0 wave
  let L0:=actualOldHistorySymContourExplicit432 hs s (fun _=>1) (fun _=>1)
    p.cutX p.cutC η K a rX rC (g0.scale 0) wave
  let uL:=actualOldHistorySymCompressionResolventBetweenIso432 hs s p.X (fun _=>1)
    p.Ustar (fun _=>1) p.cutX p.cutC η K a rX rX rC rC g0 (g0.scale 0)
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ wave wave 0 0
  ⟨actualNativeFieldToPaper N cutF V,p,W,D,L,L0,fun i=>uL.shape i i⟩

/-- The actual fine and coarse records are sampled as the
literal original independent RHS ξ fields; no component
priority selector. This numerical constructor takes their
actual already selected records and original site frames,
not a new law or free repaired array. -/
def actualOldHistorySymHeldFromRHSInstruction432
    (V:Config N.val)(U:Config M.val)
    (gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (ξF:ActualOldRHSRepairInstruction432 (n:=N.val))
    (ξC:ActualOldRHSRepairInstruction432 (n:=M.val))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)(wave:ℂ):
    ActualOldHistoryHeldBundle432 N M Read:=
  actualOldHistorySymHeldFromRHS432 hs s cutF cutC η K a readX readVs readC Gin Gout V
    (actualOldRHSRepairRecordValue432 V gf aF RF ξF)
    (actualOldRHSRepairRecordValue432 U gc aC RC ξC)
    d0 χ forest wave

end Step17Source.Occupied.Marked
