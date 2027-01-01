import MassBridge.GridMotion

/-! Only pairs of upper words enter the cell inequality. Both words are allowed to range over the entire positive half of each fixed box. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}

def FilledMass (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ → ∃ (K : ℝ) (r : ℕ), 1 ≤ K ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) → ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w → ‖massWord D i N w‖ ≤ K ^ (2 * H) ^ 4

def PairFaces (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (W : Fin 2 → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → FaceEstimate D i μ W

def PairPositive (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ W : Fin 2 → Word,
    (∀ j, Strict tr i μ δ D.G (W j)) → ∀ (c : Fin 2 → ℂ) (η : ℝ), 0 < η →
      ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
        ‖∑ x, ∑ y, star (c x) * c y * massWord D i N (reflW D.θ μ (W x) ++ W y) - t‖ ≤ η

def Interface (D : Notes tr) (z : Constants) : Prop :=
  ∀ᶠ i in atTop, Floor tr i ∧ ScalarPowers tr z i ∧ PairFaces D i

theorem pair_positive (v : Conventions D) (p : NumberData D z) (e : Interface D z) :
    PairPositive D := by
  filter_upwards [e] with i h μ δ hd W hw c η hη
  exact coordinate_form h.1 p h.2.1 v hd hw (h.2.2 μ δ hd W hw) c hη

#print axioms MassBridge.FilledMass
#print axioms MassBridge.PairFaces
#print axioms MassBridge.PairPositive
#print axioms MassBridge.Interface
#print axioms MassBridge.pair_positive

end MassBridge
end
