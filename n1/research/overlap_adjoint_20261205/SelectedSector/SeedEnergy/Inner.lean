import SeedEnergy.Operators

/-! One list of physical inputs on the original owner. All assignment and witness proofs come from the intact sector, positions and complete source labels. -/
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
open ActualInnerOwnerRefinement851 ActualOwnerEnergyBinding851
variable {o : ActualInnerComponent (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 3 ≤ r)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)
open ActualPhysicalRowPriceBinding851 ActualNativeOwnerFineCount851
  ActualPhysicalRowsBuild851 ActualOwnerEnergyBinding851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)
variable (b : B → ActualNativeFaceSelectorBall851.Site m)
variable {nf nb nc R : ℕ} {α η : ℝ} {region : Finset C}
    (hf : slots Finset.univ (fun i => {f i}) nf)
    (hb : slots Finset.univ (fun i => {b i}) nb)
    (hg : slots Finset.univ (fun i => {g i}) nc)
open SeedReserves (rf rn rc)
variable [DecidableEq F] [DecidableEq B] {L g₀ σ reserve : ℝ}
local notation "S" => sites l V δ fine block
local notation "M" => actualInnerMask (sites l V δ fine block) r o

structure Local (hf : slots Finset.univ (fun i => {f i}) nf)
    (hb : slots Finset.univ (fun i => {b i}) nb)
    (hg : slots Finset.univ (fun i => {g i}) nc)
    (A₀ : Config (l*m)) (U Q V : Config m) (δ D W t r L g₀ σ reserve : ℝ)
    (Ac : Finset C) where
  labels : Roster X f g b A₀ U Q
  flags : bad V δ ⊆ bad U X.tc
  time : t = X.t
  chart : ℝ
  native : SeedReserves.Native X D W chart r
  caps : SeedAnnulus.Caps X L
  operator : Operators X
  region : Finset C
  R : ℕ
  α : ℝ
  η : ℝ
  rows : ComparisonRows X f g b region R α η
  radius : (R:ℝ) ≤ 2*r/5
  paths : Paths X f g b Ac region r
  patches : SeedAffected.Patches X Ac f b g r (SeedReserves.large g₀) L σ
  reach : X.rsel*Real.log (2/X.t) ≤ r
  finePrice : ℝ
  noisePrice : ℝ
  extra : ℝ
  budget : ℝ
  floor : SeedReserves.Floor X D W reserve extra finePrice noisePrice
  fineBound : SeedAffected.fineCol X _ native (data X f g b hf hb hg rows operator) ≤ finePrice
  noiseBound : SeedAffected.bondCol X _ native (data X f g b hf hb hg rows operator) ≤ noisePrice
  cost : SeedAffected.affectedPrice X _ native (data X f g b hf hb hg rows operator) L nc ≤ budget
  delay : SeedReserves.Late r X.t (SeedReserves.large g₀) σ W (size nf nb R α η)
    chart (SeedAffected.quietPrice L nc) budget extra reserve (capacity nc R)

include sector in
theorem inner (hD : 2*D ≤ 1) (k : K → ActualNativeFaceSelectorBall851.Site m)
    (H : Local X f g b hf hb hg A₀ U Q V δ D W t r L g₀ σ reserve (rawOwned M g)) :
    2*reserve*t^2*(actualInnerSeeds S r o).card ≤ rawOwnedEnergy M f b g k X.eval := by
  have hr := H.delay.radius
  have ht := H.caps.time
  have stay := holds (o := o) hr sector X f g b H.labels H.time hD ht
  have near := ranges X f g b hf hb hg H.rows H.labels.labels H.paths H.radius
  have actual := witnesses (o := o) X f g b hr sector H.labels H.time H.flags
  rw [H.time]
  exact SeedAffected.inner X _ H.native (data X f g b hf hb hg H.rows H.operator)
    f b g S H.floor H.delay (torus_volume m) H.reach SeedBudget.four k o
    ⟨H.caps,near,stay,H.patches,hg,H.fineBound,H.noiseBound,H.cost,le_rfl⟩
    (closed hr sector X f g b H.labels H.time hD ht) actual

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.Local
#print axioms XuGap.SeedEnergy.inner
