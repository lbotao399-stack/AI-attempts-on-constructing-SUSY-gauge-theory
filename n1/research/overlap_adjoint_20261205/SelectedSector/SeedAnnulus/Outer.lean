import SeedAnnulus.Local

/-! The physical (10.9) energy and the negative selected (10.15) square now obey the per-site lower bound required by the original seed payment. -/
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
variable {o : originalFullSeedComponent851 (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 1 ≤ r)
    (inAnn : annulus (sites l V δ fine block) r o x = true)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)
open ActualPhysicalRowPriceBinding851 ActualNativeOwnerFineCount851
  ActualPhysicalRowsBuild851 ActualOwnerEnergyBinding851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)
variable (reg₀ : Registration X f g A₀ U)
    (hs : 0 < X.rsel) (thin : X.rsel*Real.log (2/X.t) ≤ r)
    (hD : 2*D ≤ 1) (ht : 0 < X.t) (hit : t = X.t) (hr' : 3 ≤ r)
    (stable : ∀ y, dist x y ≤ 2*r → y ∈ bad U X.tc → y ∈ bad V δ)
open ActualSixPhysicalRows851 ActualCompulsoryOwnerFinal851
variable {A : Type} [Fintype A]
    (b : B → ActualNativeFaceSelectorBall851.Site m)
    (k : K → ActualNativeFaceSelectorBall851.Site m)
    (aff : A → ActualNativeFaceSelectorBall851.Site m)
    (selected : A → Bool) (cur : A → ℝ) {w L σ : ℝ} {nc na : ℕ}

include sector inAnn hr' hD in
theorem outer (data : Local X f g b aff selected cur A₀ U Q V δ r t W L σ w x)
    (hw : 0 ≤ w) (small : r*t ≤ 1)
    (cg : slots Finset.univ (fun i => {g i}) nc)
    (ca : slots Finset.univ (fun i => {aff i}) na) :
    -(w * loss (coefficient nc na L) r σ t) ≤
      w*rawOwnedEnergy (atSite x) f b g k X.eval + negativeAffine (atSite x) aff selected cur := by
  have hr₁ : 1 ≤ r := by linarith
  have ht₁ := data.cap.time
  have hfit : X.t ≤ r*t := by
    rw [data.threshold]
    exact le_mul_of_one_le_left ht₁.le hr₁
  have hf := selector inAnn sector X f g data.labels data.radius data.reach hD ht₁ data.threshold hr'
  have hb := noise_test hr₁ inAnn sector X f g b aff selected cur data
  have hc := coarse_test hr₁ inAnn X f g data.labels data.stable data.cap.primed
  have shiftCost := matching X f b (atSite x) aff selected cur data.cap data.size hf hb data.segment
  have h := combined X (atSite x) f b g k aff selected cur data.cap hw hfit small
    (Real.exp_nonneg (-σ*r)) hf hc (fun q hq => ⟨data.transport q hq⟩) shiftCost
  rw [← data.threshold] at h
  refine le_trans ?_ h
  rw [neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (charges hr₁ (data.threshold.symm ▸ ht₁.le)
    σ L (counted cg x) (marked selected ca x)) hw

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.outer
