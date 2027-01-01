import SeedEnergy.Comparison

/-! Only the absolute M and N columns, the N rows and the two orders of the coarse transported row are required in addition to the native reserve data. -/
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
variable (w : ComparisonRows X f g b region R α η)
open ActualSixPhysicalRows851

structure Operators where
  total : ℝ
  coarse : ℝ
  pos : 0 ≤ total
  cap : 0 ≤ coarse
  input : ∀ j, ∑ p, |X.M p j| ≤ total
  output : ∀ j, ∑ p, |X.N p j| ≤ total
  complement : ∀ p, ∑ j, |X.N p j| ≤ total
  row : ∀ p i, ∑ q, |X.ellc (p,i) q| ≤ coarse
  col : ∀ q, ∑ p, |X.ellc p q| ≤ coarse

def data (O : Operators X) : SeedAffected.Data X (boxes X f g b hf hb hg w) where
  total := O.total
  coarse := O.coarse
  fine := α
  noise := η
  pos := O.pos
  cap := O.cap
  boxFine := w.finePos
  boxNoise := w.noisePos
  boxes := size_nn X f g b w nf nb
  input := O.input
  output := O.output
  complement := O.complement
  row := O.row
  col := O.col
  fineEntry := w.fineCap
  noiseEntry := w.noiseCap

structure Paths (Ac region : Finset C) (r : ℝ) : Prop where
  coarse : Ac ⊆ region
  fromFine : ∀ i : CC C, i.1 ∈ Ac → ∀ j : FC F, X.M (.inl j) i ≠ 0 →
    dist (g i.1) (f j.1) ≤ 2*r/5
  fromNoise : ∀ i : CC C, i.1 ∈ Ac → ∀ j : BC B, X.M (.inr j) i ≠ 0 →
    dist (g i.1) (b j.1) ≤ 2*r/5
  transport : ∀ i j, X.ell i j ≠ 0 → X.df i.1 j.1 + 2 ≤ 2*r/5
  output : ∀ i, i.1 ∈ Ac → ∀ j, X.ellc i j ≠ 0 →
    j.1 ∈ region ∧ dist (g i.1) (g j.1) ≤ 2*r/5

omit [Fintype K] [DecidableEq C] in
include hf hb hg w in
theorem ranges {Ac : Finset C} (h : SeedAnnulus.Registration X f g A₀ U)
    (paths : Paths X f g b Ac region r) (radius : (R:ℝ) ≤ 2*r/5) :
    SeedAffected.Ranges X (boxes X f g b hf hb hg w) Ac f b g r := by
  refine ⟨paths.coarse,paths.fromFine,paths.fromNoise,?_,paths.output,
    fun q hq i hi => (w.input q hq i hi).trans radius,
    fun q hq i hi => (w.bond q hq i hi).trans radius⟩
  intro i j hij
  have a := SeedAnnulus.projected X f g h i.1 j.1
  have h₁ := dist_triangle (f i.1) (SeedAnnulus.base X i.1) (f j.1)
  have h₂ := dist_triangle (SeedAnnulus.base X i.1) (SeedAnnulus.base X j.1) (f j.1)
  rw [dist_comm (SeedAnnulus.base X j.1) (f j.1)] at h₂
  linarith only [h₁,h₂,h.fine i.1,h.fine j.1,a,paths.transport i j hij]

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.Operators
#print axioms XuGap.SeedEnergy.data
#print axioms XuGap.SeedEnergy.Paths
#print axioms XuGap.SeedEnergy.ranges
