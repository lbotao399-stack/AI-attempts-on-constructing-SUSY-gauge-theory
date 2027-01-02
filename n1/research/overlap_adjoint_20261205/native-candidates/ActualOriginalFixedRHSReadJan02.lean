import ActualOldRHSRepairReferenceBorel432
import ActualOldHeldPairReadSupport432
import B7ActualOldRHSXiPhysicalReadAttachment432
import ActualOriginalCorrectedReadRosterJan02

/-! Exact original fixed RHS instruction read locality on one Used
chart; no changing record or priority-selected repair. All relative
read statements here hold with the same original outer sample,
fine/coarse ξ, Haar frames, and forest. Cross outer sample read
attachment is separate. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.OriginalFixedRHSReadJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairScheduleLocalReads851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
open ActualOldPhysicalRead432

variable {n m:ℕ}[NeZero n][NeZero m]
variable (RF:ActualOldRHSRepairInstruction432 (n:=n))
local notation "CF"=>actualExtendedRepairCellComplex432 RF.cells

/-- Per-link actual original physical owner closure. The extended
virtual rank5 cells are not physical owners. This is precisely
the same closure used by the original full raw read attachment. -/
def fixedRepairRawReads (e:Link n):Finset (Link n):=CF.closure (CF.owns e)

theorem fixedRHSRepairValueLocal (U V:Config n)(gf:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)(e:Link n)
    (h:∀l∈fixedRepairRawReads RF e,U l=V l):
    actualOldRHSRepairRecordValue432 U gf a R RF e=
      actualOldRHSRepairRecordValue432 V gf a R RF e := by
  have hp:ClosureAgree CF (gaugeFrame gf U) (gaugeFrame gf V) (CF.owns e):=by
    intro l hl
    simp [gaugeFrame,h l hl]
  have hgen:=generatedReferenceLocalAt CF (gaugeFrame gf U) (gaugeFrame gf V)
    a (actualExtendedRepairTolerance432 R) (actualExtendedRepairRank432 RF.rank)
    (actualExtendedRepairNet432 RF.net) 5 e hp
  unfold actualOldRHSRepairRecordValue432 actualPhysicalRepairGeneratedReference432
  change (gf e.1)⁻¹ * _ * ((gf (advance e.1 e.2))⁻¹)⁻¹ =
    (gf e.1)⁻¹ * _ * ((gf (advance e.1 e.2))⁻¹)⁻¹
  rw [hgen]

variable (F:ActualAuxiliaryForestPaths n)

/-- Native dependence of the six existing read tokens in the fixed
outer/ξ/frame chart. Raw and column support is physical fine;
incoming reads the entire actual owner closure even if its
negative test failed. Coarse/outer site values do not vary with
the current fine Used completion. This is not a cross-sample rule. -/
def fixedRoleRawReads :ActualOldPhysicalRead432 n m→Finset (Link n)
  | .raw e=>{e}
  | .column e=>actualOldColumnRawReads432 F e
  | .incoming e=>fixedRepairRawReads RF e
  | .coarse _=>∅
  | .fineSite _=>∅
  | .coarseSite _=>∅

/-- Exact observed agreement of the physical raw links that the role
uses; not a statement that the variables under the integral are
identically zero or that bare and repaired fields coincide. -/
def fixedRoleAgree (U V:Config n)(r:ActualOldPhysicalRead432 n m):Prop:=
  ∀e∈fixedRoleRawReads (m:=m) RF F r,U e=V e

theorem fixedRoleRawEq (U V:Config n)(e:Link n)
    (h:fixedRoleAgree (m:=m) RF F U V (.raw e)):U e=V e:=
  h e (by simp [fixedRoleRawReads])

theorem fixedRoleIncomingEq (U V:Config n)(gf:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)(e:Link n)
    (h:fixedRoleAgree (m:=m) RF F U V (.incoming e)):
    actualOldRHSRepairRecordValue432 U gf a R RF e=
      actualOldRHSRepairRecordValue432 V gf a R RF e :=
  fixedRHSRepairValueLocal RF U V gf a R e h

/-- Exactly the old complete raw read decoder already contains the
actual per-token closure. No additional artificial whole-lattice
repair read is necessary. Negative owner reads are paid once. -/
theorem fixedRoleRaw_subset_original
    (rs:List (ActualOldPhysicalRead432 n m))(guardRaw:Finset (Link n))
    (r:ActualOldPhysicalRead432 n m)(hr:r∈rs):
    fixedRoleRawReads RF F r ⊆ actualOldRHSCompleteFineRawRead432 RF F rs guardRaw := by
  classical
  intro e he
  unfold actualOldRHSCompleteFineRawRead432 ActualOldPhysicalRead432.fullRawSet
    actualOldCompleteRawReadUnion432
  cases r with
  | raw l=>
    have hl:e=l:=by simpa [fixedRoleRawReads] using he
    subst e
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    unfold rawSet
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨.raw l,hr,rfl⟩
  | column l=>
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨l,?_,he⟩
    unfold columnSet
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.column l,hr,rfl⟩)
  | incoming l=>
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨l,?_,he⟩
    unfold incomingSet
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.incoming l,hr,rfl⟩)
  | coarse l=>simp [fixedRoleRawReads] at he
  | fineSite x=>simp [fixedRoleRawReads] at he
  | coarseSite x=>simp [fixedRoleRawReads] at he

theorem fixedRoleAgree_of_completeRaw (U V:Config n)
    (rs:List (ActualOldPhysicalRead432 n m))(guardRaw:Finset (Link n))
    (h:∀e∈actualOldRHSCompleteFineRawRead432 RF F rs guardRaw,U e=V e):
    ∀r∈rs,fixedRoleAgree RF F U V r :=
  fun r hr e he=>h e (fixedRoleRaw_subset_original RF F rs guardRaw r hr he)

end Step17Source.Occupied.OriginalFixedRHSReadJan02
end
