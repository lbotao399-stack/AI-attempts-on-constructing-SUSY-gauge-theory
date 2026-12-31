import ActualFirstHardCompoundCrossing432
import ActualFirstPhysicalTreeQ1Insertion432

/-! Exact actual hard-fine stationary tree root receipt and crossing
root case. A genuine chosen raw hard forest must have the original
compoundNativeParent roots; no arbitrary root choice or canonical
tree replacement. The actual positive crossing flag then supplies
both exact physical roots used in the Q1 insertion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}

/-- True chosen stationary RAW HARD-FINE root alignment to the
literal physical hard-two→centered MID parent. A root-grid existence
or arbitrary tree endpoint certificate alone is insufficient. -/
def ActualFirstHardTreeParentReceipt432 (L:ℕ)(cutN:Paper.Lattice N)
    (tree:ActualStationaryPaperTree (N*2)):Prop:=
  ∀x:Paper.Lattice (N*2),tree.root x=
    actualFirstRawHardCoarseRoot432 L cutN (actualFirstCenteredCompoundParent432 N M L cutN x)

/-- Exact source reindex from genuine chosen native hard-fine
forest. The input equality is precisely the actual original physical
parent/root receipt of that native roster, not a free chosen root. -/
theorem actualFirstRawHardNativeParentReceipt432 (L:ℕ)(cutN:Paper.Lattice N)
    (cutHard:Paper.Lattice (N*2))(F:ActualAuxiliaryForestPaths (N*2).val)
    (hroot:∀x:Site (N*2).val,
      siteEquiv (N*2) cutHard (F.root x)=actualFirstRawHardCoarseRoot432 L cutN
        (actualFirstCenteredCompoundParent432 N M L cutN (siteEquiv (N*2) cutHard x))):
    ActualFirstHardTreeParentReceipt432 (M:=M) L cutN
      (actualFirstRawHardTreeFromNative432 cutHard F):=by
  intro x
  have h:=hroot ((siteEquiv (N*2) cutHard).symm x)
  simpa [actualFirstRawHardTreeFromNative432] using h

/-- Actual physical crossing selection gives the exact local
Q1 root case on this same genuine chosen hard fine tree. This is
valid from both actual flag conditions even if modular parent
endpoints would alias (no crossing rediscovery). -/
theorem actualFirstTreeRootCaseOfCompound432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutN:Paper.Lattice N)(tree:ActualStationaryPaperTree (N*2))
    (hTree:ActualFirstHardTreeParentReceipt432 (M:=M) step.L cutN tree)(e:FineLink N):
    ActualFirstTreeEdgeRootCase432 step cutN tree e
      (actualFirstCrossingBond432 N M step.L cutN e):=by
  classical
  unfold actualFirstCrossingBond432
  by_cases h:actualFirstCompoundCrosses432 N step.L cutN e.1 e.2
  · rw [if_pos h]
    change tree.root e.1=actualFirstRawHardCoarseRoot432 step.L cutN
      (actualFirstCenteredCompoundParent432 N M step.L cutN e.1) ∧
      tree.root (e.1+Paper.unitStep e.2)=actualFirstRawHardCoarseRoot432 step.L cutN
        (actualFirstCenteredCompoundParent432 N M step.L cutN e.1+Paper.unitStep e.2)
    refine ⟨hTree e.1,?_⟩
    rw [hTree,actualFirstCompoundParentStep432 N M step.L cutN hNM e.1 e.2,if_pos h]
  · rw [if_neg h]
    change tree.root (e.1+Paper.unitStep e.2)=tree.root e.1
    rw [hTree,hTree,actualFirstCompoundParentStep432 N M step.L cutN hNM e.1 e.2,if_neg h]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardNativeParentReceipt432
#print axioms Step17Source.Occupied.Marked.actualFirstTreeRootCaseOfCompound432
