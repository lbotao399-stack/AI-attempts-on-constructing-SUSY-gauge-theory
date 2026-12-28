import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Tendsto
namespace XuGap.NativeFunctionalSelection947
noncomputable section
open Filter
open scoped Topology

/-- Actual density argument with cutoff tails: every profile has
one common dense approximant for all sufficiently fine cutoffs.
Its error is bounded by the actual uniform finite seminorm. -/
theorem cauchy_extend {E:Type*} [MetricSpace E]
    (F:ℕ→E) (G:ℕ→ℕ→E)
    (hG:∀k,CauchySeq (G k))
    (happrox:∀ε>0,∃k,∀ᶠ n in atTop,dist (F n) (G k n)≤ε):
    CauchySeq F := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩:=happrox (ε/4) (by linarith)
  obtain ⟨N₁,hN₁⟩:=eventually_atTop.1 hk
  obtain ⟨N₂,hN₂⟩:=Metric.cauchySeq_iff.mp (hG k) (ε/4) (by linarith)
  refine ⟨max N₁ N₂,?_⟩
  intro m hm n hn
  calc
    _≤dist (F m) (G k m)+dist (G k m) (F n):=dist_triangle _ _ _
    _≤dist (F m) (G k m)+(dist (G k m) (G k n)+dist (G k n) (F n)):=
      add_le_add_left (dist_triangle _ _ _) _
    _<ε:=by
      have h1:=hN₁ m ((le_max_left _ _).trans hm)
      have h2:=hN₁ n ((le_max_left _ _).trans hn)
      have h3:=hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      rw [dist_comm (G k n) (F n)]
      linarith

/-- Extend the selected dense test values to every fixed
admissible separated profile using completeness of its value
space. No independent subsequence is selected for that profile. -/
theorem tendsto_extend {E:Type*} [MetricSpace E] [CompleteSpace E]
    (F:ℕ→E) (G:ℕ→ℕ→E) (v:ℕ→E)
    (hG:∀k,Tendsto (G k) atTop (𝓝 (v k)))
    (happrox:∀ε>0,∃k,∀ᶠ n in atTop,dist (F n) (G k n)≤ε):
    ∃f:E,Tendsto F atTop (𝓝 f):=
  cauchySeq_tendsto_of_complete (cauchy_extend F G (fun k=>(hG k).cauchySeq) happrox)

end
end XuGap.NativeFunctionalSelection947
#print axioms XuGap.NativeFunctionalSelection947.cauchy_extend
#print axioms XuGap.NativeFunctionalSelection947.tendsto_extend

