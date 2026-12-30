import PairedWords.GridTable

/-! Use a common scalar in the four charts, with odd refinement and the finite coefficient rules at the coarse link plane. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ} [NeZero n]

structure OddGrid (D : Notes tr) (K : TableFamily tr) (r : ℕ → ℕ) : Prop where
  pos : 0 < D.a₀
  odd : ∀ᶠ N in atTop, D.a₀ = ((2*r N + 1 : ℕ) : ℝ) * tr.a N
  rule : ∀ᶠ i in atTop, ∀ μ, ∀ V ∈ D.G, ∀ᶠ N in atTop,
    (K i N).Rule (r N) μ V (D.θ μ V)

variable {K : TableFamily tr} {r : ℕ → ℕ}

theorem OddGrid.cell (h : OddGrid D K r) :
    ∀ᶠ i in atTop, ∀ μ, CellData (resetScalar D (sampleScalar (aligned K r μ))) i μ
      (sampleScalar (averaged K)) D.a₀ := by
  filter_upwards [h.rule] with i hi μ
  rw [← aligned_average K r μ]
  apply JetInputs.cell
  intro V hv
  filter_upwards [hi μ V hv,h.odd] with N hn he
  exact ⟨2*r N + 1,by omega,he.ge,(K i N).period_offset hn.period _,hn.mirror⟩

def PlaneComparison (D : Notes tr) (K : TableFamily tr) (r : ℕ → ℕ) : Prop :=
  ∀ᶠ i in atTop, ∀ μ, AtPeriod (resetScalar D (sampleScalar (aligned K r μ))) i μ

theorem OddGrid.reflection (h : OddGrid D K r)
    (hv : Conventions (resetScalar D (sampleScalar (averaged K))))
    (hc : PlaneComparison D K r) :
    ReflectionPositiveO (resetScalar D (sampleScalar (averaged K))) := by
  apply averaged_reflection hv h.pos
  filter_upwards [h.cell,hc] with i hi ci μ
  exact ⟨sampleScalar (aligned K r μ),ci μ,hi μ⟩

#print axioms PairedWords.OddGrid
#print axioms PairedWords.OddGrid.cell
#print axioms PairedWords.PlaneComparison
#print axioms PairedWords.OddGrid.reflection

end PairedWords
end
