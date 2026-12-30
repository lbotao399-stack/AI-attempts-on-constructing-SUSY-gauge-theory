import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Random series with the actual totalized sum convention

Using all finite sets is important. Convergence of the partial
sums in just one order is not the definition of summability.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.SharpLow

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace E]

theorem borel_series (f : ℕ → Ω → E) (h : ∀ k, Measurable (f k)) :
    Measurable (fun ω => ∑' k, f k ω) := by
  haveI : MeasurableAdd₂ E := ⟨continuous_add.measurable⟩
  let S := {ω | Summable (fun k => f k ω)}
  let g := fun (s : Finset ℕ) (ω : Ω) => ∑ k ∈ s, f k ω
  have hg : ∀ s, Measurable (g s) := fun s => Finset.measurable_sum s (fun i _ => h i)
  have hs : MeasurableSet S := measurableSet_exists_tendsto (l := atTop) hg
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun s : Finset ℕ => S.indicator (g s)) (fun s => (hg s).indicator hs) ?_
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hw : ω ∈ S
  · simp only [Set.indicator_of_mem hw]
    have ha : Summable (fun k => f k ω) := hw
    exact ha.hasSum
  · have ha : ¬Summable (fun k => f k ω) := hw
    simp only [Set.indicator_of_not_mem hw,tsum_eq_zero_of_not_summable ha]
    exact tendsto_const_nhds

#print axioms XuGap.SharpLow.borel_series

end XuGap.SharpLow
