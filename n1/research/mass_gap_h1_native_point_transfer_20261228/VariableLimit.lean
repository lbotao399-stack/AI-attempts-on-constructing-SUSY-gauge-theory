import Mathlib.Order.Filter.Curry
import XuGap.ChartUnit

/-! Changing the separation after a fixed-separation limit. No common threshold for the inner sequence is required. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {α E : Type} [PseudoMetricSpace E] {l : Filter α}

theorem curry_proper (l : Filter α) [l.NeBot] :
    (l.curry (atTop : Filter ℕ)).NeBot := by
  constructor
  rw [ne_eq,← Filter.empty_mem_iff_bot]
  intro h
  obtain ⟨i,hi⟩ := (Filter.mem_curry_iff.mp h).exists
  obtain ⟨n,hn⟩ := hi.exists
  exact hn

theorem variable_limit (u : α → ℕ → E) (v : α → E) (a : E)
    (hv : ∀ᶠ i in l, Tendsto (u i) atTop (𝓝 (v i))) :
    Tendsto (fun p : α × ℕ => u p.1 p.2) (l.curry atTop) (𝓝 a) ↔
      Tendsto v l (𝓝 a) := by
  rw [Metric.tendsto_nhds,Metric.tendsto_nhds]
  constructor
  · intro h ε he
    have h₂ := Filter.eventually_curry_iff.mp (h (ε/2) (half_pos he))
    filter_upwards [h₂,hv] with i hi e
    obtain ⟨n,hn,k⟩ := (hi.and (Metric.tendsto_nhds.mp e _ (half_pos he))).exists
    rw [dist_comm] at k
    exact (dist_triangle (v i) (u i n) a).trans_lt
      ((add_lt_add k hn).trans_eq (add_halves ε))
  intro h ε he
  rw [Filter.eventually_curry_iff]
  filter_upwards [h _ (half_pos he),hv] with i hi e
  filter_upwards [Metric.tendsto_nhds.mp e _ (half_pos he)] with n hn
  exact (dist_triangle (u i n) (v i) a).trans_lt
    ((add_lt_add hn hi).trans_eq (add_halves ε))

#print axioms XuGap.NativeSchwartz.curry_proper
#print axioms XuGap.NativeSchwartz.variable_limit
end XuGap.NativeSchwartz
