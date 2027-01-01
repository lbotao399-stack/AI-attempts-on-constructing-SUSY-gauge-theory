import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Finite product of genuine nonnegative integrable real densities,
rewritten as the actual product density on the same finite product
measure. No probabilistic independence of interacting fields. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
noncomputable section
variable {I:Type}[Fintype I]{X:Type}[MeasurableSpace X]
theorem actualOldNativeFiniteProductDensity432
    (μ:I→Measure X)[∀i,SigmaFinite (μ i)]
    (f:I→X→ℝ)(hf:∀i,Integrable (f i) (μ i))(hn:∀i x,0≤f i x):
    Measure.pi (fun i=>(μ i).withDensity (fun x=>ENNReal.ofReal (f i x)))=
      (Measure.pi μ).withDensity (fun z=>ENNReal.ofReal (∏i,f i (z i))):=by
  classical
  haveI hFin (i:I):IsFiniteMeasure ((μ i).withDensity (fun x=>ENNReal.ofReal (f i x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (hf i) (Eventually.of_forall (hn i))]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ fun i _=>hs i),
    Measure.restrict_pi_pi]
  have hi:∀i, Integrable (f i) ((μ i).restrict (s i)):=fun i=>(hf i).restrict
  have hprod:=Integrable.fintype_prod_dep (μ:=fun i=>(μ i).restrict (s i)) hi
  rw [←ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall fun z=>Finset.prod_nonneg (fun i _=>hn i (z i))),
    integral_fintype_prod_eq_prod]
  simp_rw [withDensity_apply _ (hs _),←ofReal_integral_eq_lintegral_ofReal (hi _)
    (Eventually.of_forall (hn _))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (hn i))]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFiniteProductDensity432
