import SelectedSector.MeasuredSource
import SelectedSector.Threshold
import SelectedSector.Comparison

/-! The fixed magnetic history supplies the same nonzero scalar as the
common ordered collision. No sign symmetry is used in the first
application. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (S₁ l) W L}
    {D₀ : Roster C S₁ (fun l => (U l).fields)}
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar} {τ : ℕ → ℝ} {D : Catalogue W}
variable {a : OriginalRealCompactTest} {d : Direction A}
open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {X J₀ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Fintype J₀] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set X} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₀}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)
variable (B₀ : Tags F Q bar) (h : Sample D₀) (ha : Anchored C s a)
    (u : Collision F s a ξ d I) (w : D₀.stress J D) (hτ : Tendsto τ atTop atTop)

include B₀ h ha u w hτ in
theorem History.ready (hm : H₀.matches P) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∀ᵐ l ∂C.ν, MeasuredSource (U l) C J D P I τ → Realized (U l) C J ξ := by
  obtain ⟨hp,hz,hb,hr,hi⟩ := H₀.lower hm
  have hn : ξ ≠ 0 := fun he => hr.ne' (by rw [he,Complex.zero_re])
  obtain ⟨R⟩ := extraction_exists
  refine ⟨hp,hz,hb,hr,hi,?_⟩
  filter_upwards [u.selected B₀ h ha,w.selected D B₀] with l he hc
  intro m
  exact m.application R hτ he.1 he.2 hn (hc he.1)

include B₀ h ha u w hτ in
theorem History.conull (hm : H₀.matches P)
    (hs : ∀ᵐ l ∂C.ν, MeasuredSource (U l) C J D P I τ) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₂.lowerMargin / (vacuumCeiling H₀.Cv S₂.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 ∧
    ∀ᵐ l ∂C.ν, Realized (U l) C J ξ := by
  obtain ⟨hp,hz,hb,hr,hi,he⟩ := H₀.ready B₀ h ha u w hτ hm
  exact ⟨hp,hz,hb,hr,hi,hs.mp he⟩

#print axioms XuGap.SelectedSector.History.ready
#print axioms XuGap.SelectedSector.History.conull
end XuGap.SelectedSector
