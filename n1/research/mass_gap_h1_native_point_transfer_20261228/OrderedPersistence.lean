import D4Bridge.MeasuredPeriods
import D4Bridge.OrderedCutoffs

/-! The chosen sequence does not depend on the pair of profiles or the signed test. The bound holds after both extractions with fine cutoff first. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {p : PatchChoice} {W₀ R₀ J₀ r₀ C₀ a₀ e₀ d₀ : ℝ}
    {A : Boxes S} {l : ℕ → ℕ}
    {v : Chosen p S C₀ a₀ r₀ J₀ R₀ e₀} {w : VacuumTime S C₀ a₀ r₀ W₀}
    {f g : MagCoord → ℝ}
variable {I : Type*} [Countable I] {z : I → ContinuousMap UnitBox ℝ}

theorem ordered_persistence
    {P : Set ℕ} {u φ : ℕ → ℕ} (hφ : StrictMono φ)
    {cost loss : ℕ → ℕ → ℝ} {G : ℝ} (h : persistentWeights P u φ cost loss G)
    (a : Admissible v w d₀ A (l ∘ u)) (hz : ∀ i, 0 ≤ z i) :
    ∃ (L : OrderedBoxes v w d₀ A (l ∘ u)) (K : CutLimits A (l ∘ u) hz),
      K.φ = L.φ ∧ K.ψ = L.ψ ∧ K.readAt = L.stage ∧
      (∃ η : ℕ → ℕ, StrictMono η ∧ L.φ = φ ∘ η) ∧
      ∀ f g, 0 ≤ f → 0 ≤ g → ∀ κ : ℝ, 0 < κ →
        periodProbes A l f g κ cost loss P →
        ∀ᶠ t in inOrder, periodPrice κ G ≤ commonWeight (L.stage t) f g := by
  obtain ⟨L,K,η,hη,eq,fine,large,same⟩ := shared_cutoffs a hφ hz
  refine ⟨L,K,fine,large,same,⟨η,hη,eq⟩,?_⟩
  intro f g hf hg κ hk raw
  apply Filter.eventually_curry_iff.mpr
  filter_upwards [L.large.tendsto_atTop.eventually (h A l f g hf hg κ hk raw)] with i hi
  simp only [OrderedBoxes.stage,eq,Function.comp_apply]
  exact hη.tendsto_atTop.eventually hi

#print axioms XuGap.NativeSchwartz.ordered_persistence
end XuGap.NativeSchwartz
