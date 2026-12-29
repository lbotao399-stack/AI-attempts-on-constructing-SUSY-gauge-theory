import D4Bridge.RegulatorMarks
import D4Bridge.OrderedRegulator

/-! Select the periods and the fine sequence using the coupling data alone. Any later admissible box family using those same data inherits the lower estimate. -/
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

/-- Every fixed row only needs its own eventual estimate. -/
def periodProbes (A : Boxes S) (l : ℕ → ℕ) (f g : MagCoord → ℝ)
    (κ : ℝ) (cost loss : ℕ → ℕ → ℝ) (P : Set ℕ) :=
  ∀ᶠ i in atTop, i ∈ P → ∀ᶠ k in atTop,
    markedProbe (A.fixed (l i) k) f g (κ - loss i k) (Real.exp (cost i k))

def periodPrice (κ G : ℝ) := (κ/2)^2 / Real.exp G

/-- One fine sequence works before selecting the physical compensated prices. -/
def persistentWeights (P : Set ℕ) (u φ : ℕ → ℕ) (cost loss : ℕ → ℕ → ℝ) (G : ℝ) : Prop :=
  ∀ {S : MagneticScales} (A : Boxes S) (l : ℕ → ℕ) (f g : MagCoord → ℝ),
    0 ≤ f → 0 ≤ g → ∀ κ : ℝ, 0 < κ → periodProbes A l f g κ cost loss P →
      ∀ᶠ i in atTop, ∀ᶠ k in atTop,
        periodPrice κ G ≤ commonWeight (A.fixed (l (u i)) (φ k)) f g

theorem probe_persistence {P : Set ℕ} {u φ : ℕ → ℕ} (hu : StrictMono u) (hφ : StrictMono φ)
    (hp : ∀ n, u n ∈ P) {cost loss : ℕ → ℕ → ℝ} {G : ℝ}
    (h : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in atTop, ∀ k ≥ n,
      cost (u n) (φ k) ≤ G ∧ loss (u n) (φ k) ≤ κ / 2) :
    persistentWeights P u φ cost loss G := by
  intro S A l f g hf hg κ hk raw
  filter_upwards [hu.tendsto_atTop.eventually raw,h κ hk] with n hn hv
  filter_upwards [hφ.tendsto_atTop.eventually (hn (hp n)),eventually_ge_atTop n] with k localTest hnk
  exact marked_probe_weight _ hf hg hk (hv k hnk).2 (hv k hnk).1 localTest

theorem persistent_prices {P : Set ℕ} {u φ : ℕ → ℕ} (hφ : StrictMono φ)
    {cost loss : ℕ → ℕ → ℝ} {G : ℝ} (h : persistentWeights P u φ cost loss G)
    (a : Admissible v w d₀ A (l ∘ u))
    (hf : 0 ≤ f) (hg : 0 ≤ g) {κ : ℝ} (hk : 0 < κ)
    (raw : periodProbes A l f g κ cost loss P) :
    ∃ L : OrderedBoxes v w d₀ A (l ∘ u),
      (∃ η : ℕ → ℕ, StrictMono η ∧ L.φ = φ ∘ η) ∧
      ∀ᶠ t in inOrder, periodPrice κ G ≤ commonWeight (L.stage t) f g :=
  ordered_weights a hφ (h A l f g hf hg κ hk raw)

#print axioms XuGap.NativeSchwartz.periodProbes
#print axioms XuGap.NativeSchwartz.periodPrice
#print axioms XuGap.NativeSchwartz.persistentWeights
#print axioms XuGap.NativeSchwartz.probe_persistence
#print axioms XuGap.NativeSchwartz.persistent_prices
end XuGap.NativeSchwartz
