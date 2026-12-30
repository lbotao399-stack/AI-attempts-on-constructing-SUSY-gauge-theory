import SectorFourth.Word

/-! Choose one diagonal for finitely many measurements after the scale, shift and bump limits. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
variable {J : Type} [Fintype J] {X : Type} [MetricSpace X]

def ThreeLimits (x : ℕ → ℕ → ℕ → X) (c : X) : Prop :=
  ∃ (g : ℕ → ℕ → X) (b : ℕ → X),
    (∀ k h, Tendsto (x k h) atTop (𝓝 (g k h))) ∧
    (∀ k, Tendsto (g k) atTop (𝓝 (b k))) ∧
    Tendsto b atTop (𝓝 c)

theorem ThreeLimits.eventual {x : ℕ → ℕ → ℕ → X} {c : X}
    (a : ThreeLimits x c) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ h in atTop, ∀ᶠ n in atTop, dist (x k h n) c < ε := by
  obtain ⟨g,b,hn,hh,hk⟩ := a
  filter_upwards [Metric.tendsto_nhds.mp hk ε hp] with k he
  filter_upwards [((hh k).dist tendsto_const_nhds).eventually (gt_mem_nhds he)] with h he'
  exact ((hn k h).dist tendsto_const_nhds).eventually (gt_mem_nhds he')

theorem simultaneous_three {x : J → ℕ → ℕ → ℕ → X} {c : J → X}
    (a : ∀ i, ThreeLimits (x i) (c i)) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ h in atTop, ∀ᶠ n in atTop, ∀ i, dist (x i k h n) (c i) < ε := by
  have hk := eventually_all.mpr fun i => (a i).eventual hp
  filter_upwards [hk] with k he
  filter_upwards [eventually_all.mpr he] with h he'
  exact eventually_all.mpr he'

#print axioms SectorRunning.ThreeLimits
#print axioms SectorRunning.ThreeLimits.eventual
#print axioms SectorRunning.simultaneous_three

end SectorRunning
end
