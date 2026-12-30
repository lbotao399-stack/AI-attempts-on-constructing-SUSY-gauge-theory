import SelectedSector.JetAlphabet
import SelectedSector.MeasuredPair
import SelectedSector.BareMargin

/-! The massless and residual A measurements use the same table and
the same bare parameters at each pair of indices, but each subtracts
its own mean. The two-letter experiment is fixed before the limits. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H]
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D₀ : Variations S V₀}
    {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    (R : Primary D₀ W L J) [Countable J]

variable {Period Cutoff : Type*} {p : Filter Period} {c : Period → Filter Cutoff}
    (A : Schedule p c) (T : Period → Cutoff → Table W)

structure Slabs where
  h : ℕ
  k : ℕ
  x : Spatial
  y : Spatial
  wait₁ : ℕ
  wait₂ : ℕ

def Slabs.pair (w : Slabs) (i : Bool × W) : List (Insert (Bool × W)) :=
  place w.h w.k 0 [⟨i,w.x,0,w.wait₁⟩,⟨i,w.y,w.wait₂,0⟩]

omit [AddCommGroup W] [Module ℂ W] in
theorem Slabs.separated (w : Slabs) (i : Bool × W) : (w.pair i).Pairwise earlier :=
  (place.ordered w.h w.k [⟨i,w.x,0,w.wait₁⟩,⟨i,w.y,w.wait₂,0⟩] 0).2

def Primary.massless (d : Period) (t : Cutoff) (l : List (Insert (Bool × W))) : ℂ :=
  (R.polynomial (T d t) (ActualU1ResidualStage.zeroRef (A.stage d t).reference)).read
    (l.map R.mark)

def Primary.agree (l : List (Insert (Bool × W))) : Prop :=
  ∀ᶠ d in p, Tendsto (fun t => R.samples A T d t l - R.massless A T d t l) (c d) (𝓝 0)

theorem Primary.experiment {i : Bool × W} {ξ : ℂ} (w : Slabs)
    (u : SlabLimits R.M R.Ω p c (R.samples A T))
    (hc : Chiral R.fields i) (hv : PairValue R.fields i ξ) :
    OrderedLimit p c (fun d t => R.samples A T d t (w.pair i)) ξ :=
  R.euclidean_pair u hc hv w.h w.k ⟨i,w.x,0,w.wait₁⟩ ⟨i,w.y,w.wait₂,0⟩ rfl rfl

#print axioms XuGap.SelectedSector.Slabs
#print axioms XuGap.SelectedSector.Slabs.pair
#print axioms XuGap.SelectedSector.Slabs.separated
#print axioms XuGap.SelectedSector.Primary.massless
#print axioms XuGap.SelectedSector.Primary.agree
#print axioms XuGap.SelectedSector.Primary.experiment
end XuGap.SelectedSector
