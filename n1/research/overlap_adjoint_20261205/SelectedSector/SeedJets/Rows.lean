import SeedJets.ProfileCount

/-! One-site incidence for each primitive anchor family suffices. Coarse, mismatch and defect remain distinct. The two copies of a selected affine parent carry no extra channel weight. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist Index)
open AxialCopies (bad incident cell)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open Filter Topology WickJets
open ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedComponentIntegrated851 ActualGeneratedMandatorySplit851
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {F B C K A H : Type} [Fintype H] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] (d : Anchors m F B C K A H)
    {nf nb nc nk na : ℕ}
local notation "G" => geometry l V δ fine block tree r d

structure LocalRows (nf nb nc nk na : ℕ) : Prop where
  fine : ∀ i, slots Finset.univ (fun p => {d.fine i p}) nf
  noise : ∀ i, slots Finset.univ (fun b => {d.noise i b}) nb
  coarse : ∀ i, slots Finset.univ (fun q => {d.coarse i q}) nc
  compl : ∀ i, slots Finset.univ (fun k => {d.compl i k}) nk
  affine : ∀ i, slots Finset.univ (fun p => {d.affine i p}) na

omit [NeZero m] in
theorem row_count (h : LocalRows d nf nb nc nk na) :
    slots Finset.univ (fun i : LiveEnergy (F := F) (B := B) (C := C) (K := K) d.selected =>
      {energyAnchor d.fine d.noise d.coarse d.compl d.affine i.val})
      (Fintype.card H * (nf+nb+3*nc+nk+2*na)) := by
  rw [show nf+nb+3*nc+nk+2*na = nf+(nb+(nc+(nc+(nk+nc))))+(na+na) by omega]
  refine subslots (a := fun i => {energyAnchor d.fine d.noise d.coarse d.compl d.affine i})
    (channels ?_) Subtype.val Subtype.val_injective
  intro i
  exact both (both (h.fine i) (both (h.noise i) (both (h.coarse i)
    (both (h.coarse i) (both (h.compl i) (h.coarse i)))))) (both (h.affine i) (h.affine i))

def multiplicity (l h nf nb nc nk na : ℕ) :=
  h * (nf+nb+3*nc+nk+2*na) + (49*l^4 + 18)

theorem all_count (h : LocalRows d nf nb nc nk na) :
    slots Finset.univ (G).anchors (multiplicity l (Fintype.card H) nf nb nc nk na) := by
  rw [multiplicity,show 49*l^4 + 18 = l^4*4+l^4*4 + (9 + (41*l^4 + 9)) by ring]
  exact both (row_count d h) (both (paired_slots (AxialCopies.center l))
    (both key_slots (profile_count _)))

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.LocalRows
#print axioms XuGap.SeedJets.row_count
#print axioms XuGap.SeedJets.multiplicity
#print axioms XuGap.SeedJets.all_count
