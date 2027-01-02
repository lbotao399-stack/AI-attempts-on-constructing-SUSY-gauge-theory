import SeedAnnulus.Labels

/-! The compact chord range and the original local sector tests imply clipping and retention for every physical fine anchor in the annulus. -/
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

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include reg₀ sector inAnn hr' ht hit hD in
theorem sampled {p q : F} (hx : x = f p) (hd : X.df p q ≤ r) :
    chord (X.fineGroup q) ≤ X.t := by
  rw [reg₀.face,← hit]
  apply default_fine (by linarith : 1 ≤ r) inAnn sector _ (hit.symm ▸ ht) hD
  rw [hx]
  exact (fine_distance X f g reg₀ p q).trans (by linarith)

omit [Fintype B] [Fintype K] [DecidableEq C] in
include reg₀ sector inAnn hr' ht hit hD hs thin in
theorem selector (p : F) (hp : p ∈ rawOwned (atSite x) f) :
    chord (X.fineGroup p) ≤ X.t ∧ X.eval.mask p = true := by
  have hx : x = f p := by simpa only [atSite,decide_eq_true_eq] using (Finset.mem_filter.mp hp).2
  have h (q : F) (he : X.df p q ≤ r) : chord (X.fineGroup q) ≤ X.t :=
    sampled inAnn sector X f g reg₀ hD ht hit hr' hx he
  refine ⟨h p ?_,?_⟩
  · rw [reg₀.metric,faceDist,OccupiedCover.distance_self]
    simp
    linarith
  apply (retained_iff X.t X.rsel X.df (fun q => chord (X.fineGroup q)) p).mpr
  intro q
  by_contra! he
  have he' := h q (short ht hs thin he)
  have hd : 0 ≤ X.df p q := by rw [reg₀.metric,faceDist]; positivity
  exact he.not_ge (he'.trans (le_mul_of_one_le_right ht.le (Real.one_le_exp (by positivity))))

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq C] in
include reg₀ inAnn hr stable in
theorem coarse_test (htc : 0 ≤ X.tc) (q : C) (hq : q ∈ rawOwned (atSite x) g) :
    chord (X.coarseGroup q) ≤ X.tc := by
  have hx : x = g q := by simpa only [atSite,decide_eq_true_eq] using (Finset.mem_filter.mp hq).2
  have hy : dist x (anchor (reg₀.output q).1) ≤ 2*r := by
    rw [hx]
    exact (reg₀.coarse q).trans (by linarith)
  rw [reg₀.value]
  exact AxialCopies.good htc (fun h => no_flag hr inAnn hy (stable _ hy h)) _ _

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.sampled
#print axioms XuGap.SeedAnnulus.selector
#print axioms XuGap.SeedAnnulus.coarse_test
