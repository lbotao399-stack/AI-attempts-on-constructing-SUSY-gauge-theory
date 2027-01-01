import SeedAnnulus.Outer

/-! At one original sample each channel has one physical evaluator for all sites and all owners. Only an annular site requires local Taylor and transported data. -/
namespace XuGap.SeedAnnulus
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
    (locality : SeedJets.LocalRows d nf nb nc nk na) (hcost : coefficient nc na L ≤ s.outer)
    (near : Near l V δ fine block tree r d)
local notation "G" => geometry l V δ fine block tree r d

structure Stage (A₀ : Config (l*m)) (U Q : Config m) (t L : ℝ) (z : Z) where
  rows : H → Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K)
  same : ∀ i, Y.rows z i = (rows i).eval
  pieces : ∀ (i : H) (o : originalFullSeedComponent851 (G).sites (G).r) (x),
    annulus (G).sites (G).r o x = true →
      Local (rows i) (d.fine i) (d.coarse i) (d.noise i) (d.affine i) (d.selected i)
        (Y.cur z i) A₀ U Q V δ r t W L s.decay (d.w i) x

variable (h : Stage (W := W) d s Y A₀ U Q t L z)

include hr small hD sector locality hcost near h in
theorem by_site (i : H) (x : ActualNativeFaceSelectorBall851.Site m)
    (hx : annulus (G).sites (G).r o x = true) :
    -(d.w i * loss s.outer r s.decay t) ≤ siteEnergy G Y z i x := by
  let v := h.pieces i o x hx
  have ht : 0 ≤ t := v.threshold.symm ▸ v.cap.time.le
  rw [siteEnergy,h.same]
  refine le_trans ?_ (outer hx sector (h.rows i) (d.fine i) (d.coarse i)
    hD hr (d.noise i) (d.compl i) (d.affine i) (d.selected i) (Y.cur z i)
    v (near.weights i) small (locality.coarse i) (locality.affine i))
  rw [neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (sq_nonneg r)) (by positivity)) (near.weights i)

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Stage
#print axioms XuGap.SeedAnnulus.by_site
