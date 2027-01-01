import XuGap.OriginalNativeBondCoordinateMeas944

namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Config)
set_option maxHeartbeats 700000
noncomputable section

theorem originalNativeBondWithTagsMeasurable944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (w:Config n→τ→ℝ) (Q:Config n→τ→Config m)
    (hw:∀ t,Measurable (fun U=>w U t))
    (hQ:∀ t b,Measurable (fun U=>Q U t b)):
    Measurable (Function.uncurry (originalNativeBondWithTags944 y w Q)):=by
  change Measurable (fun p:Config n×Config m=>
    ∑ t,w p.1 t*originalNativeBondProduct944 m y (Q p.1 t) p.2)
  apply Finset.measurable_sum
  intro t _
  refine ((hw t).comp measurable_fst).mul ?_
  unfold originalNativeBondProduct944
  apply Finset.measurable_prod
  intro b _
  have hm₁:Measurable (fun p:Config n×Config m=>Q p.1 t b):=(hQ t b).comp measurable_fst
  have hmv:Measurable (fun V:Config m=>V b):=measurable_pi_apply b
  have hm₂:Measurable (fun p:Config n×Config m=>p.2 b):=hmv.comp measurable_snd
  exact originalNativeBondDensityMeasurable944 y _ _ hm₁ hm₂

#print axioms originalNativeBondWithTagsMeasurable944
end
end XuGap
