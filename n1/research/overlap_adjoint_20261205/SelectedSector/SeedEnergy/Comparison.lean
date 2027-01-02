import SeedEnergy.Incidence

/-! Bounded-radius local (10.5) comparisons give both overlap and row prices. The entry bounds for physical fine and noise inputs remain distinct. -/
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

structure ComparisonRows (region : Finset C) (R : ℕ) (α η : ℝ) where
  fine : C → F → ℝ
  noise : C → B → ℝ
  finePos : 0 ≤ α
  noisePos : 0 ≤ η
  positive : ∀ j i, 0 ≤ fine j i
  nonneg : ∀ j i, 0 ≤ noise j i
  fineCap : ∀ q ∈ region, ∀ i, fine q i ≤ α
  noiseCap : ∀ q ∈ region, ∀ i, noise q i ≤ η
  input : ∀ q ∈ region, ∀ i, fine q i ≠ 0 → dist (g q) (f i) ≤ R
  bond : ∀ q ∈ region, ∀ i, noise q i ≠ 0 → dist (g q) (b i) ≤ R
  chart : ∀ q ∈ region,
    rc X q ≤ (∑ i, fine q i*rf X i) + (∑ j, noise q j*rn X j)

def size (nf nb R : ℕ) (α η : ℝ) := capacity nf R*α + capacity nb R*η

variable (w : ComparisonRows X f g b region R α η)

def boxes (hf : slots Finset.univ (fun i => {f i}) nf)
    (hb : slots Finset.univ (fun i => {b i}) nb)
    (hg : slots Finset.univ (fun i => {g i}) nc)
    (w : ComparisonRows X f g b region R α η) :
    SeedReserves.Boxes X region (size nf nb R α η) (capacity nc R) where
  fine := w.fine
  noise := w.noise
  positive := w.positive
  nonneg := w.nonneg
  cap q hq := add_le_add
    (row (torus_volume m) hf _ (w.input q hq) w.finePos (w.fineCap q hq))
    (row (torus_volume m) hb _ (w.bond q hq) w.noisePos (w.noiseCap q hq))
  comparison := w.chart
  reusedF i := ball (torus_volume m) hg _ (x := f i) (fun q h =>
    w.input q (Finset.mem_filter.mp h).1 i (Finset.mem_filter.mp h).2)
  reusedB i := ball (torus_volume m) hg _ (x := b i) (fun q h =>
    w.bond q (Finset.mem_filter.mp h).1 i (Finset.mem_filter.mp h).2)

omit [Fintype C] [Fintype K] [DecidableEq C] in
include w in
theorem size_nn (nf nb : ℕ) : 0 ≤ size nf nb R α η := by
  have ha := w.finePos
  have he := w.noisePos
  unfold size
  positivity

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.ComparisonRows
#print axioms XuGap.SeedEnergy.size
#print axioms XuGap.SeedEnergy.boxes
#print axioms XuGap.SeedEnergy.size_nn
