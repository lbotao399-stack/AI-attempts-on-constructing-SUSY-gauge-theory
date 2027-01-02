import PhysicalComparison.Fields

/-! Inject the incident rows into within-cell positions and the six ordered plaquette directions. A noise row needs only its positive direction. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 NativeSchwartz
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeCurvatureChord851 (chord)
open AxialSupply (Box site lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open AxialCopies (cell center)
open ActualRepairCompatiblePair851 (fineCenter)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := SeedBudget.torus m

open SeedBudget (slots of_injection)
open ActualStoredFaceSelectorPrice851 (anchorInjective)

abbrev Direction := {ij : Fin 4 × Fin 4 // ij.1 < ij.2}

theorem six : Fintype.card Direction = 6 := by decide

omit [NeZero m] in
theorem coarse_slots : slots Finset.univ (fun i : Plaquette m => {coarsePos i}) 6 := by
  rw [← six]
  apply of_injection (fun _ i => i.2)
  intro x i _ hi j _ hj he
  exact Prod.ext (anchorInjective ((Finset.mem_singleton.mp hi).symm.trans
    (Finset.mem_singleton.mp hj))) he

omit [NeZero m] in
theorem bond_slots : slots Finset.univ (fun i : Link m => {bondPos i}) 4 := by
  change slots Finset.univ (fun i : Link m => {bondPos i}) (Fintype.card (Fin 4))
  apply of_injection (fun _ i => i.2)
  intro x i _ hi j _ hj he
  exact Prod.ext (anchorInjective ((Finset.mem_singleton.mp hi).symm.trans
    (Finset.mem_singleton.mp hj))) he

theorem fine_slots :
    slots Finset.univ (fun i : Plaquette (l*m) => {finePos (l:=l) (m:=m) i}) (l^4*6) := by
  have h : Fintype.card (ActualNativeFaceSelectorBall851.Site l × Direction) = l^4*6 := by
    simp [ActualNativeFaceSelectorBall851.Site,six,ZMod.card]
  rw [← h]
  apply of_injection (fun _ i => (Guarded.offset l m (center l) (anchor i.1),i.2))
  intro x i _ hi j _ hj he
  have eq : finePos (l:=l) (m:=m) i = finePos j :=
    (Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)
  rw [finePos,finePos,AxialCopies.cell_at,AxialCopies.cell_at] at eq
  have hdir := congrArg Prod.snd he
  exact Prod.ext (anchorInjective (Guarded.unique_site (center l) eq (congrArg Prod.fst he)))
    hdir

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.Direction
#print axioms XuGap.PhysicalComparison.six
#print axioms XuGap.PhysicalComparison.coarse_slots
#print axioms XuGap.PhysicalComparison.bond_slots
#print axioms XuGap.PhysicalComparison.fine_slots
