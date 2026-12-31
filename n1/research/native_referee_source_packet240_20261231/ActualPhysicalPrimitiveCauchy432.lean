import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter
open scoped BigOperators Topology
namespace ActualPhysicalPrimitiveCauchy
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

abbrev Sector := Fin 4→Bool

theorem actualSharpSixteenCauchy
    (L : ℕ→E) (T : Sector→ℕ→E) (h : ℕ→ℝ) (C M : Sector→ℝ) (N₀ : ℕ)
    (hh : Tendsto h atTop (𝓝 0)) (hhn : ∀n,0≤h n)
    (hC : ∀b,0≤C b) (hM : ∀b,0≤M b)
    (hexact : ∀n≥N₀,L n=∑ b,T b n)
    (hpaired : ∀ b m n,m≥N₀→n≥N₀→‖T b m-T b n‖≤C b*M b*(h m+h n)) :
    CauchySeq L := by
  let K : ℝ := ∑ b,C b*M b
  have hK : 0≤K := Finset.sum_nonneg fun b _=>mul_nonneg (hC b) (hM b)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : 0<ε/(2*(K+1)) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.eventually (Iio_mem_nhds he))
  refine ⟨max N N₀,?_⟩
  intro m hm n hn
  have hm₀ : m≥N₀ := (le_max_right _ _).trans hm
  have hn₀ : n≥N₀ := (le_max_right _ _).trans hn
  have hm' : h m<ε/(2*(K+1)) := hN m ((le_max_left _ _).trans hm)
  have hn' : h n<ε/(2*(K+1)) := hN n ((le_max_left _ _).trans hn)
  rw [dist_eq_norm,hexact m hm₀,hexact n hn₀,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b,‖T b m-T b n‖ := norm_sum_le _ _
    _ ≤ ∑ b,C b*M b*(h m+h n) := Finset.sum_le_sum fun b _=>hpaired b m n hm₀ hn₀
    _ = K*(h m+h n) := by simp only [K,Finset.sum_mul]
    _ < ε := by
      have hsum : h m+h n<ε/(K+1) := by
        have heq : ε/(2*(K+1))+ε/(2*(K+1))=ε/(K+1) := by field_simp [show K+1 ≠ 0 by linarith]; ring
        linarith
      have hpos : 0<K+1 := by linarith
      have hmul := (lt_div_iff₀ hpos).mp hsum
      nlinarith [hhn m,hhn n]
end
end ActualPhysicalPrimitiveCauchy
#print axioms ActualPhysicalPrimitiveCauchy.actualSharpSixteenCauchy
