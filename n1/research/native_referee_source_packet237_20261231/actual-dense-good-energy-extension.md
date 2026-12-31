# Exact dense-good bounded-deficit sign extension

Existing ActualGrowthDenseExtension432.lean defines LocalLimitContinuation and GoodApproaches and proves conditional scalar growth continuation. Its actual finite analytic producer (ActualEnergyAnalyticRows432.lean and Cauchy/diagonal) supplies same-history H′(δ)=H, e′(δ)=e, continuous nearby and actual LimitsAt on c∘j. No growth hypothesis required for this data. The below adapts it to the retained PR2368 seventh sign field, preserving all exact quantifiers. Apply good-coupling EnergyNonnegOn at deficit K+1 and same ε; for original H≤K, the continuous H′ values eventually ≤K+1, so pass the closed lower bound of e directly. This avoids choosing a perturbed bad δ sequence explicitly. Every Ward statement remains at good δ only. Source-only; no compile.

```lean
import ActualGrowthDenseExtension432

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

def EnergyNonnegOn {fam : CouplingFamily} (S : Disk fam) (E : Set ℝ) : Prop :=
  ∀ K : ℝ,∀ ε > 0,∀ᶠ i in atTop,∀ δ∈Ioo fam.lo fam.hi,δ∈E→
    ∀ c,StrictMono c→∀ H r e,LimitsAt S δ i c H r e→H≤K→-e≤ε

theorem nonneg_of_dense_good {fam : CouplingFamily} {S : Disk fam} {E : Set ℝ}
    (src : EnergyNonnegOn S E)
    (dense : GoodApproaches (fam := fam) E)
    (cont : LocalLimitContinuation S) : EnergyNonneg S := by
  intro K ε hε
  filter_upwards [src (K+1) ε hε] with i hi
  intro δ hδ c hc H r e hs hK
  obtain ⟨j,H',r',e',hj,hH,hr,he,hHC,heC,hlim⟩ := cont.extend i δ hδ c hc H r e hs
  obtain ⟨x,hx,hxmem⟩ := dense δ hδ
  have hrow := hx.eventually hlim
  have hHL : Tendsto (fun n=>H' (x n)) atTop (𝓝 H) := by
    simpa only [Function.comp_apply,hH] using hHC.tendsto.comp hx
  have hHlt : H<K+1 := by linarith
  have hHtail : ∀ᶠ n in atTop,H' (x n)<K+1 :=
    hHL.eventually (lt_mem_nhds hHlt)
  have hineq : ∀ᶠ n in atTop,-e' (x n)≤ε := by
    filter_upwards [hrow,hHtail] with n hn hhn
    exact hi (x n) (hxmem n).1 (hxmem n).2 (c∘j) (hc.comp hj) _ _ _ hn hhn.le
  have heL : Tendsto (fun n=>-e' (x n)) atTop (𝓝 (-e)) := by
    simpa only [Function.comp_apply,he] using (heC.tendsto.comp hx).neg
  exact le_of_tendsto heL hineq

end ChargeCalibration
#print axioms ChargeCalibration.nonneg_of_dense_good
```

This works with any same original common good dense set E (in particular complement of countable trajectory exceptional δ). It does not assume EnergyGrowth or ScalarEstimates.growth. The only closed inequality passed is original eventual sign at bounded K. D01 accepted equivalent bad-sequence perturbation; this proof strengthens to direct scalar continuation at already-proven good sign and uses no ε/2 change. Source import currently includes unused ChargeCalibration.Growth type but no theorem dependency uses a growth assumption. If desired split LocalLimitContinuation/GoodApproaches into standalone module with original Energy.Family only to remove unnecessary import; definitional content unchanged. No score claimed.
