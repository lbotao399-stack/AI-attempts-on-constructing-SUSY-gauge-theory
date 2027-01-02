import SeedEnergy.Inner

/-! The channel used in every inner component is exactly the physical evaluator of the annular estimate at this sample. The H2 and H200 contributions now supply both fields of Energy. -/
namespace XuGap.SeedEnergy
noncomputable section
open scoped BigOperators

open SeedBudget NativeSchwartz ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (nativeSupDist faceDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V U Q : Config m} {δ r t D W c : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)} {A₀ : Config (l*m)}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualGeneratedComponentIntegrated851 ActualPhysicalRowPriceBinding851
  ActualOwnerEnergyBinding851 ActualInnerOwnerRefinement851 ActualInnerUnionReserve851
variable {F B C K A H : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    [Fintype A] [Fintype H] {Z : Type} {z : Z} {tree : Finset (Link (l*m))}
    (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
    (Y : ActualOwnerValues (Z := Z) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
    {L : ℝ} {nf nb nc nk na : ℕ}
    {o : originalFullSeedComponent851 (sites l V δ fine block) r}
    (hr : 3 ≤ r) (small : r*t ≤ 1) (hD : 2*D ≤ 1)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)
    (locality : SeedJets.LocalRows d nf nb nc nk na) (hcost : SeedAnnulus.coefficient nc na L ≤ s.outer)
    (near : Near l V δ fine block tree r d)
local notation "G" => geometry l V δ fine block tree r d
variable [DecidableEq F] [DecidableEq B] {g₀ : ℝ}

structure Stage (locality : SeedJets.LocalRows d nf nb nc nk na)
    (A₀ : Config (l*m)) (U Q : Config m) (D W t L g₀ : ℝ) (z : Z) where
  outside : SeedAnnulus.Stage (W := W) d s Y A₀ U Q t L z
  inside : ∀ (i : H) (v : ActualInnerComponent (G).sites (G).r),
    Local (outside.rows i) (d.fine i) (d.coarse i) (d.noise i)
      (locality.fine i) (locality.noise i) (locality.coarse i) A₀ U Q V δ D W t r L
        g₀ s.decay s.reserve (rawOwned (actualInnerMask (G).sites (G).r v) (d.coarse i))

include hr small hD sector hcost near in
theorem payment (J T : Type) [Fintype J] [Fintype T]
    (stage : Stage d s Y locality A₀ U Q D W t L g₀ z) :
    Energy G Y (rates l (SeedJets.standard s) J T) t z o := by
  refine SeedAnnulus.payment d s Y hr small hD sector locality hcost near stage.outside J T ?_
  intro i v _
  exact inner (o := v) sector (stage.outside.rows i) (d.fine i) (d.coarse i) (d.noise i)
    (locality.fine i) (locality.noise i) (locality.coarse i) hD (d.compl i) (stage.inside i v)

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.Stage
#print axioms XuGap.SeedEnergy.payment
