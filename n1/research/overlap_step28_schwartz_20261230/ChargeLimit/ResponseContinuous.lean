import ChargeLimit.ResponseTaylor

/-! Continuity of the divided difference also when the parameter approaches zero jointly with the background field. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

namespace Taylor
variable {X : Type} [TopologicalSpace X] {f : ℝ → X → ℝ}

lemma at_zero (hf : ∀ x, ContDiff ℝ 2 (fun t => f t x))
    (hd : Continuous (fun z : ℝ × X => second f z.1 z.2)) (x : X) :
    ContinuousAt (fun z : ℝ × X => rem f z.1 z.2) (0,x) := by
  choose s hs he using (fun z : ℝ × X => intermediate hf z.1 z.2)
  have ht : Tendsto Prod.fst (𝓝 ((0:ℝ),x)) (𝓝 0) := continuousAt_fst
  have l := (tendsto_const_nhds (x:=(0:ℝ))).min ht
  have u := (tendsto_const_nhds (x:=(0:ℝ))).max ht
  rw [min_self] at l
  rw [max_self] at u
  have ht' : Tendsto s (𝓝 ((0:ℝ),x)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun z => (hs z).1) (fun z => (hs z).2)
  change Tendsto _ _ (𝓝 (rem f 0 x))
  rw [zero]
  exact ((hd.tendsto (0,x)).comp (ht'.prodMk_nhds continuousAt_snd)).congr'
    (Eventually.of_forall fun z => (he z).symm)

theorem continuous (hf : ∀ x, ContDiff ℝ 2 (fun t => f t x))
    (hc : Continuous (fun z : ℝ × X => f z.1 z.2)) (hi : Continuous (first f))
    (hd : Continuous (fun z : ℝ × X => second f z.1 z.2)) :
    Continuous (fun z : ℝ × X => rem f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  by_cases ht : t = 0
  · subst t
    exact at_zero hf hd x
  have h0 : Continuous (fun z : ℝ × X => f 0 z.2) :=
    hc.comp (continuous_const.prodMk continuous_snd)
  have hr : ContinuousAt (fun z : ℝ × X =>
      (f z.1 z.2 - (f 0 z.2 + z.1 * first f z.2)) / z.1^2) (t,x) :=
    (hc.sub (h0.add (continuous_fst.mul (hi.comp continuous_snd)))).continuousAt.div
      (continuous_fst.pow 2).continuousAt (pow_ne_zero 2 ht)
  apply hr.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds ht)] with z hz
  exact if_neg hz

end Taylor

end ChargeLimit.Thermal
