import ActualOrdinaryRegisteredRawCenteredCoordinate432
import ActualPhysicalRowMatrixRegistration432

/-! Direct original packet203 registered M_f read client.
SOURCE ONLY: external original target imports are not in the current
strict replay DAG; the recovered Fourier core and original full flat
module must be registered coherently, not imported as duplicate
declarations. Original donors: packet203 row registration
05e4e99149daa35fe26157b0644bec4ff68efc4c; packet199 ordinary symbols
a7979eaa1fbfba8d49f35c528265d635ecd076ef; original full physical
flat entry 31a6a2e2c559f47516a6b59e8c2798675e3febbb; original actual
grouped read list 7e782ccfd095e2ccaca1740050d6174d5200d623.
No identification of the A0 and M_f numerical symbols. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section

variable {n:ℕ}[NeZero n]

theorem actualOldRegisteredA0OriginalPathReadsEq432(x:Site n)(p:List Step):
    actualRouteReads x p=actualA0OriginalNativeRouteReads432 x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    unfold actualRouteReads actualA0OriginalNativeRouteReads432
    rw [ih]
    cases s <;> rfl

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)

theorem actualOldRegisteredMfNativeResidueEq432(x:Site N.val):
    registeredResidue step.L step.hL x=
      actualA0OriginalNativeRegisteredResidue432 step x:=rfl

theorem actualOldRegisteredMfNativeParentEq432(x:Site N.val):
    nativeCenteredParent (m:=M.val) step.L x=
      actualA0OriginalNativeRegisteredParent432 (M:=M) step x:=rfl

theorem actualOldRegisteredMfNativeRouteEq432(x:Site N.val)(z:LiftVector):
    canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)=
      actualA0OriginalNativeRawRegisteredRoute432 step x z:=rfl

theorem actualOldRegisteredMfNativeReadsEq432(x:Site N.val)(z:LiftVector):
    actualRouteReads x (canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z))=
      actualA0OriginalNativeRawRegisteredRouteReads432 step x z:=by
  rw [actualOldRegisteredMfNativeRouteEq432,actualOldRegisteredA0OriginalPathReadsEq432]
  rfl

theorem actualOldRegisteredMfNativeCellHit432(x:Site N.val)(y:Site M.val)(z:LiftVector):
    registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y↔
      ∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k:=by
  rw [actualOldRegisteredMfNativeParentEq432]
  unfold registeredCellHit
  have h:∀k,toNativeSite y k=actualA0OriginalNativeSiteCoord432 y k:=by
    intro k
    unfold toNativeSite
    rw [←actualA0OriginalNativeCoordinateVal432]
    exact ZMod.natCast_zmod_val _
  simp_rw [h]

/-- Genuine original finite mixed gauge M_f row, fixed chart scalar
S/step/row and original bounded lifted roster. Agreement only on
the true copied Ubar path reads, and only for the structural actual
hit/cut labels. No new numerical path, no alternate field role. -/
theorem actualOldRegisteredMfNativeCompleteReads432
    (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
    (Ubar Ubar':Config N.val)(R:ℕ)(x:Site N.val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:∀u:Fin 4→Fin(2*R+1),
      let z:=boundedLiftVector R u
      registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y→
      (actualA0OriginalNativeRawRegisteredRoute432 step x z).length≤R→
      ∀e∈actualA0OriginalNativeRawRegisteredRouteReads432 step x z,Ubar e=Ubar' e):
    registeredOrdinaryMf S step row Ubar R x y a b ca cb=
      registeredOrdinaryMf S step row Ubar' R x y a b ca cb:=by
  classical
  unfold registeredOrdinaryMf
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  split
  · rename_i hHit
    unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    rw [actualOldRegisteredMfNativeRouteEq432]
    split
    · rename_i hCut
      congr 1
      unfold gaugeTransportEntry
      rw [actualA0OriginalNativeRawRegisteredTransportRead432 step Ubar Ubar' x
        (boundedLiftVector R u) (h u hHit hCut)]
    · rfl
  · rfl

end
end Step17Source.Occupied.Marked
