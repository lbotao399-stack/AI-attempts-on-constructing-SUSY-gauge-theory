import SeedAnnulus.Stage

/-! Corollary 10.4 on the true full-component annulus. This supplies the outer field of the same Energy used in the differentiated seed estimate. -/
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

open ActualSeedOwnerCardinality851 Filter Topology

theorem delayed (p : Comparison) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      3 ≤ r ∧ r*t ≤ 1 ∧ s*Real.log (2/t) ≤ r := by
  filter_upwards [logs.eventually (eventually_ge_atTop 3),cubic p zero_le_one 1 zero_lt_one,
    selector_delay p hs] with g₀ hx h h'
  intro g r t β b
  change 3 ≤ Real.log ((g₀^2)⁻¹) at hx
  exact ⟨le_trans (by nlinarith) b.r_lo,by simpa using h b,h' b⟩

variable (h : Stage (W := W) d s Y A₀ U Q t L z)
include hr small hD sector locality hcost near h

theorem actual (ht : 0 < t) (o : originalFullSeedComponent851 (G).sites (G).r) (i : H) :
    -(d.w i * (s.outer*4*1001^4*r^6*(t^3+t*Real.exp (-s.decay*r))) *
      (nativeOwnerCount (G).sites (G).r o:ℝ)) ≤ annularEnergy G Y z o i := by
  have h₁ := channel G Y z o (torus_volume m) (show 1 ≤ r by linarith)
    SeedBudget.four s.outer_nn ht i (near.weights i)
    (by_site d s Y hr small hD sector locality hcost near h i)
  norm_num at h₁ ⊢
  exact h₁

theorem payment (J T : Type) [Fintype J] [Fintype T]
    (inner : ∀ i u, u ∈ actualInnerOwnersOfFull (G).sites (G).r o →
      2*s.reserve*t^2*((actualInnerSeeds (G).sites (G).r u).card:ℝ) ≤
        rawOwnedEnergy (actualInnerMask (G).sites (G).r u) (d.fine i) (d.noise i)
          (d.coarse i) (d.compl i) ((h.rows i).eval)) :
    Energy G Y (rates l (SeedJets.standard s) J T) t z o := by
  refine ⟨?_,by_site d s Y hr small hD sector locality hcost near h⟩
  intro i u hu
  rw [h.same]
  exact inner i u hu

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.delayed
#print axioms XuGap.SeedAnnulus.actual
#print axioms XuGap.SeedAnnulus.payment
