import XuGap.OriginalNativeRelativeProduct944
import XuGap.OriginalNativeBondTagsMass944
namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Config gaugeHaar linkMeasure)
set_option maxHeartbeats 1500000

/-- True actual earlier tag/Config may determine both predictor and
frame. Relative raw link product at a deterministic coupling retains
the same conditional law even with arbitrary tag-dependent local
observable. No new independently sampled physical field. -/
theorem originalNativeRelativeTaggedRead944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (hy:0≤y) (w:Config n→τ→ℝ)
    (Q C:Config n→τ→Config m) (U:Config n) (f:τ→Config m→ℝ):
    (∑ t,w U t*(∫ v,f t (originalNativeRelativeEquiv944 (Q U t) (C U t) v)*
       originalNativeBondProduct944 m y (Q U t) v ∂linkMeasure m))=
      ∑ t,w U t*(∫ u,f t u ∂originalNativeProductMeasure944 (fun _:Link m=>y)):=by
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  exact originalNativeRelativeRead944 (fun _:Link m=>y) (fun _=>hy) (Q U t) (C U t) (f t)

/-- Predraw orientation and tags disappear from the relative law itself
if the observable reads only relative noise, but are retained in all
earlier state dependence. This is the exact conditional product needed
by deterministic-temperature nonlinear comparator. -/
theorem originalNativeRelativeTagIndependent944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (hy:0≤y) (w:Config n→τ→ℝ) (hw:∀ U,∑ t,w U t=1)
    (Q C:Config n→τ→Config m) (U:Config n) (f:Config m→ℝ):
    (∑ t,w U t*(∫ v,f (originalNativeRelativeEquiv944 (Q U t) (C U t) v)*
       originalNativeBondProduct944 m y (Q U t) v ∂linkMeasure m))=
      ∫ u,f u ∂originalNativeProductMeasure944 (fun _:Link m=>y):=by
  rw [originalNativeRelativeTaggedRead944 y hy w Q C U (fun _=>f),
    ←Finset.sum_mul,hw,one_mul]

theorem originalNativeRelativeJointIndependent944 {τ:Type} [Fintype τ] {n m:ℕ}
    (y:ℝ) (hy:0≤y) (w:Config n→τ→ℝ) (hw:∀ U,∑ t,w U t=1)
    (Q C:Config n→τ→Config m) (μ:Measure (Config n)) (f:Config n→Config m→ℝ):
    (∫ U,∑ t,w U t*(∫ v,f U (originalNativeRelativeEquiv944 (Q U t) (C U t) v)*
       originalNativeBondProduct944 m y (Q U t) v ∂linkMeasure m) ∂μ)=
      ∫ U,∫ u,f U u ∂originalNativeProductMeasure944 (fun _:Link m=>y) ∂μ:=by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U=>originalNativeRelativeTagIndependent944 y hy w hw Q C U (f U)

#print axioms originalNativeRelativeTaggedRead944
#print axioms originalNativeRelativeTagIndependent944
#print axioms originalNativeRelativeJointIndependent944
end
end XuGap
