import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace ActualU12ChargedFlux851
open Filter
open scoped Topology

theorem fixed_normalized_read_scalar (c : Fin 2 → Fin 2 → ℂ) (s : ℕ → ℂ) (f : ℂ)
    (hf : f ≠ 0) (hs : ∀ n, s n ≠ 0)
    (h : ∀ i j, Tendsto (fun n => c i j / s n) atTop (𝓝 (if i = j then f else 0))) :
    c 0 0 ≠ 0 ∧ (∀ i j, c i j = if i = j then c 0 0 else 0) := by
  have h00 : Tendsto (fun n => c 0 0 / s n) atTop (𝓝 f) := by simpa using h 0 0
  have hne : c 0 0 ≠ 0 := by
    intro hz
    have hzlim : Tendsto (fun n : ℕ => c 0 0 / s n) atTop (𝓝 0) := by
      simp [hz]
    exact hf (tendsto_nhds_unique h00 hzlim)
  refine ⟨hne, ?_⟩
  intro i j
  have ht : Tendsto (fun n => (c i j / c 0 0) * (c 0 0 / s n)) atTop
      (𝓝 ((c i j / c 0 0) * f)) := tendsto_const_nhds.mul h00
  have he : (fun n => (c i j / c 0 0) * (c 0 0 / s n)) = (fun n => c i j / s n) := by
    funext n
    field_simp [hne, hs n]
  rw [he] at ht
  have hv := tendsto_nhds_unique ht (h i j)
  split_ifs at hv ⊢ with hij
  · have hz : c i j / c 0 0 = 1 := by
      apply (mul_right_cancel₀ hf)
      simpa using hv
    exact (div_eq_iff hne).mp hz |>.trans (one_mul _)
  · have hz : c i j / c 0 0 = 0 := by
      exact (mul_eq_zero.mp hv).resolve_right hf
    exact (div_eq_zero_iff.mp hz).resolve_right hne

end ActualU12ChargedFlux851
#print axioms ActualU12ChargedFlux851.fixed_normalized_read_scalar
