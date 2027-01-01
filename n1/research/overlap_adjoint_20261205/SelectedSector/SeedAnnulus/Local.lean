import SeedAnnulus.Affine

/-! The local analytic inputs to the annular theorem consist of rows, transport and path data at the same physical sample, with current and reference flags linked on the inspected sites. -/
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

structure Local (A₀ : Config (l*m)) (U Q : Config m) (V : Config m) (δ r t W L σ w : ℝ)
    (x : ActualNativeFaceSelectorBall851.Site m) where
  labels : Registration X f g A₀ U
  bond : B → Link m
  noise : ∀ j, chord (X.noiseGroup j) = TreeSlice.noise U Q (bond j)
  place : ∀ j, dist (b j) (anchor (bond j).1) ≤ 2
  stable : ∀ y, dist x y ≤ 2*r → y ∈ bad U X.tc → y ∈ bad V δ
  threshold : t = X.t
  cap : Caps X L
  size : Sizes X W L
  radius : 0 < X.rsel
  reach : X.rsel*Real.log (2/X.t) ≤ r
  transport : ∀ q ∈ rawOwned (atSite x) g, Patch X.eval q L (r*t) (Real.exp (-σ*r))
  segment : Interpolation X f b (atSite x) aff selected cur w L

variable (data : Local X f g b aff selected cur A₀ U Q V δ r t W L σ w x)

include data inAnn hr sector in
theorem noise_test (j : B) (hj : j ∈ rawOwned (atSite x) b) :
    chord (X.noiseGroup j) ≤ 2*(W*X.t) := by
  have hx : x = b j := by simpa only [atSite,decide_eq_true_eq] using (Finset.mem_filter.mp hj).2
  rw [data.noise,← data.threshold]
  exact default_noise hr inAnn sector _
    (by have e := data.place j; rw [← hx] at e; exact e.trans (by linarith))

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Local
#print axioms XuGap.SeedAnnulus.noise_test
