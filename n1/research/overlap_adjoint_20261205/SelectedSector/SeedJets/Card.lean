import SeedJets.Rows

/-! The complete mandatory count and hence the jet rate are extensive in the number of typed seeds, uniformly in the torus volume. -/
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

open KernelJets (ownerRate expense expense_one)
variable [DecidableEq C] {D : ℝ}

omit [DecidableEq C] in
theorem card (h : LocalRows d nf nb nc nk na) (hr : 0 ≤ r) :
    ((originalFullMandatoryAll851 (G).sites (G).r (G).kind (G).anchors).card:ℝ) ≤
    price 4 (multiplicity l (Fintype.card H) nf nb nc nk na) r *
      Fintype.card (Seeds l V δ fine block) :=
  SeedBudget.complete (torus_volume m) hr SeedBudget.four (G).kind (all_count d h)

omit [DecidableEq C] in
theorem total_rate (h : LocalRows d nf nb nc nk na) (hr : 0 ≤ r) (N : ℕ) (hd : 0 ≤ D) :
    ownerRate G N D ≤ price 4 (multiplicity l (Fintype.card H) nf nb nc nk na) r *
      Fintype.card (Seeds l V δ fine block) * (expense N Complex.exp 0*D) :=
  mul_le_mul_of_nonneg_right (card d h hr) (mul_nonneg (zero_le_one.trans (expense_one _ _ _)) hd)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.card
#print axioms XuGap.SeedJets.total_rate
