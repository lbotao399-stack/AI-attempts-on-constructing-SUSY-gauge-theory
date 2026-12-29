import XuGap.OriginalNativeNearbyMasked944
import XuGap.OriginalNativeBondTagsMass944
namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Config Link gaugeHaar linkMeasure)
set_option maxHeartbeats 1500000

theorem originalNativeMixedKernelUnit944 {I:Type} [Fintype I] [DecidableEq I]
    (S:Finset I) (y:ℝ) (hy:1 ≤ y) (q r:I→SU2):
    (∫ v,originalNativeMixedKernel944 S y q r v ∂(Measure.pi fun _=>gaugeHaar))=1:=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  let f:I→SU2→ℝ:=fun i v=>if i∈S then originalNativeBondDensity944 (2*y) (r i) v
    else originalNativeBondDensity944 y (q i) v
  change (∫ v:I→SU2,∏ i,f i (v i))=1
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi:i∈S
  · simpa [f,hi] using originalNativeBondUnit944 (2*y) (by linarith) (r i)
  · simpa [f,hi] using originalNativeBondUnit944 y (by linarith) (q i)

/-- Keep the true original conditional tag mixture, including all tag
dependence on the earlier native configuration. Only selected raw
link factors change temperature/predictor. -/
def originalNativeNearbyTagKernel944 {τ:Type} [Fintype τ] {n m:ℕ}
    (S:Finset (Link m)) (y:ℝ)
    (w:Config n→τ→ℝ) (Q R:Config n→τ→Config m) (U:Config n) (V:Config m):ℝ:=
  ∑ t,w U t*originalNativeMixedKernel944 S y (Q U t) (R U t) V

theorem originalNativeNearbyTagCompare944 {τ:Type} [Fintype τ] {n m:ℕ}
    (S:Finset (Link m)) (y:ℝ) (hy:1 ≤ y)
    (w:Config n→τ→ℝ) (Q R:Config n→τ→Config m)
    (hp:∀ U t,0≤w U t) (c:Link m→ℝ)
    (hnear:∀ U t i,i∈S→y*originalNativeBondPrice944 (R U t i*(Q U t i)⁻¹)≤c i)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z)
    (U:Config n) (V:Config m):
    Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card*
      originalNativeNearbyTagKernel944 S y w Q R U V≤
      originalNativeBondWithTags944 y w Q U V:=by
  let D:=Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card
  change D*originalNativeNearbyTagKernel944 S y w Q R U V≤_
  unfold originalNativeNearbyTagKernel944 originalNativeBondWithTags944 originalNativeBondProduct944
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (originalNativeNearbyMasked944 S y hy (Q U t) (R U t) V c
    (hnear U t) hrad) (hp U t)

theorem originalNativeNearbyTagUnit944 {τ:Type} [Fintype τ] {n m:ℕ}
    (S:Finset (Link m)) (y:ℝ) (hy:1 ≤ y)
    (w:Config n→τ→ℝ) (Q R:Config n→τ→Config m)
    (hw:∀ U,∑ t,w U t=1) (U:Config n):
    (∫ V:Config m,originalNativeNearbyTagKernel944 S y w Q R U V ∂linkMeasure m)=1:=by
  unfold originalNativeNearbyTagKernel944
  have hi (t:τ): Integrable (originalNativeMixedKernel944 S y (Q U t) (R U t)) (linkMeasure m):=by
    by_contra hh
    have e:=originalNativeMixedKernelUnit944 S y hy (Q U t) (R U t)
    change (∫ V:Config m,originalNativeMixedKernel944 S y (Q U t) (R U t) V ∂linkMeasure m)=1 at e
    rw [integral_undef hh] at e
    exact zero_ne_one e
  rw [integral_finset_sum Finset.univ (fun t _=>(hi t).const_mul (w U t))]
  simp_rw [integral_const_mul]
  have hunit(t:τ): (∫ V:Config m,originalNativeMixedKernel944 S y (Q U t) (R U t) V ∂linkMeasure m)=1:=
    originalNativeMixedKernelUnit944 S y hy (Q U t) (R U t)
  simp_rw [hunit,mul_one]
  exact hw U

/-- Same earlier native configuration law and arbitrary full nonnegative
word read. No new sampling law for the earlier physical source. -/
theorem originalNativeNearbyTagJointRead944 {τ:Type} [Fintype τ] {n m:ℕ}
    (S:Finset (Link m)) (y:ℝ) (hy:1 ≤ y)
    (w:Config n→τ→ℝ) (Q R:Config n→τ→Config m)
    (hp:∀ U t,0≤w U t) (c:Link m→ℝ)
    (hnear:∀ U t i,i∈S→y*originalNativeBondPrice944 (R U t i*(Q U t i)⁻¹)≤c i)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z)
    (μ:Measure (Config n)) (f:Config n×Config m→ℝ) (hf:∀ z,0≤f z)
    (hQ:Integrable (fun z=>f z*originalNativeBondWithTags944 y w Q z.1 z.2) (μ.prod (linkMeasure m)))
    (hR:Integrable (fun z=>f z*originalNativeNearbyTagKernel944 S y w Q R z.1 z.2) (μ.prod (linkMeasure m))):
    Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card*
      (∫ z,f z*originalNativeNearbyTagKernel944 S y w Q R z.1 z.2 ∂(μ.prod (linkMeasure m)))≤
      ∫ z,f z*originalNativeBondWithTags944 y w Q z.1 z.2 ∂(μ.prod (linkMeasure m)):=by
  let D:=Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card
  change D*(∫ z,f z*originalNativeNearbyTagKernel944 S y w Q R z.1 z.2 ∂(μ.prod (linkMeasure m)))≤_
  rw [←integral_const_mul]
  refine integral_mono (hR.const_mul D) hQ fun z=>?_
  calc
    _=f z*(D*originalNativeNearbyTagKernel944 S y w Q R z.1 z.2):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (originalNativeNearbyTagCompare944 S y hy w Q R hp c hnear hrad z.1 z.2) (hf z)

#print axioms originalNativeNearbyTagJointRead944
#print axioms originalNativeMixedKernelUnit944
#print axioms originalNativeNearbyTagCompare944
#print axioms originalNativeNearbyTagUnit944
end
end XuGap
