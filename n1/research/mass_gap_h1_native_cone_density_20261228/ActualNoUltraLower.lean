import XuGap.ActualFiniteBandUltralimitNativeWitness
noncomputable section
open Filter Topology
namespace XuGap
theorem actual_nonnegative_tendsto_zero_of_no_ultraLower (b : ℕ → ℝ)
    (hb : ∀ i, 0≤b i)
    (h : ∀ U : Ultrafilter ℕ, (U:Filter ℕ)≤atTop →
      ∀ c>0, ¬∀ᶠ i in (U:Filter ℕ), c<b i) : Tendsto b atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (hb i)
  · intro a ha
    by_contra hn
    have hbad : ∀ᶠ i in (U:Filter ℕ), ¬b i<a := Ultrafilter.eventually_not.2 hn
    apply h U hU (a/2) (by positivity)
    filter_upwards [hbad] with i hi
    exact (by linarith : a/2<a).trans_le (not_lt.mp hi)
#print axioms XuGap.actual_nonnegative_tendsto_zero_of_no_ultraLower
end XuGap
