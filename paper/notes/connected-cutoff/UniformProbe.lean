import CompactTests
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Ring

/-! # A single finite test family for a tail of linear observations -/
namespace Paper.Occupied
open Filter
open scoped Topology

theorem uniform_probe_limit {ι E : Type*} [PseudoMetricSpace E] [Zero E]
    {K : Set E} (hK : IsCompact K) (A : Set ι) (L : ι → E → ℂ)
    (hl : ∀ i ∈ A, ∀ x y : E, dist (L i x) (L i y) ≤ dist x y)
    (hz : ∀ i ∈ A, L i 0 = 0)
    (w : ℕ → ι → ℂ) (v : ι → ℂ)
    (h : ∀ᶠ n in atTop, ∀ i ∈ A, ∀ j ∈ A, ∀ r : ℝ,
      (∀ x ∈ K, dist (L i x) (L j x) ≤ r) → dist (w n i) (w n j) ≤ r)
    (hv : ∀ i ∈ A, Tendsto (fun n => w n i) atTop (𝓝 (v i))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ A, dist (w n i) (v i) < ε := by
  obtain ⟨s,hs,ha⟩ := compact_test_net hK A L hl hz (half_pos (half_pos hε))
  have hu : ∀ᶠ n in atTop, ∀ j : {j // j ∈ s}, dist (w n j) (v j) < ε / 2 :=
    eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hv j (hs j j.property)) _ (half_pos hε)
  filter_upwards [hu,h] with n hn ht
  intro i hi
  obtain ⟨j,hj,hij⟩ := ha i hi
  have h' := hs j hj
  have hh : dist (v j) (v i) ≤ ε / 2 / 2 := by
    rw [dist_comm]
    exact le_of_tendsto ((hv i hi).dist (hv j h')) (h.mono fun _ he => he i hi j h' _ hij)
  refine (dist_triangle _ (w n j) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add (ht i hi j h' _ hij) (dist_triangle _ (v j) _)) ?_
  have he := add_lt_add_of_lt_of_le (hn ⟨j,hj⟩) hh
  exact (add_lt_add_of_le_of_lt (le_refl _) he).trans_eq (by ring)

end Paper.Occupied
