import ChargeLimit.OrbitPatch.Rotate

/-! Averaging preserves Haar integrals exactly. The orbit mean commutes with pointwise multiplication by gauge-invariant factors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}

lemma rotate (V : GaugeField N) :
    Continuous (fun g : Links (Lattice N) => gaugeTransform g V) := by
  unfold gaugeTransform
  fun_prop

lemma integrable (hf : Continuous f) (V : GaugeField N) :
    Integrable (fun g => f (gaugeTransform g V)) (rotations N) :=
  (hf.comp (rotate V)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma invariant (hf : Continuous f) (h : Links (Lattice N)) (V : GaugeField N) :
    mean f (gaugeTransform h V) = mean f V := by
  have ht : Continuous (fun g : Links (Lattice N) => f (gaugeTransform g V)) :=
    hf.comp (rotate V)
  rw [mean,mean]
  conv_rhs =>
    rw [show rotations N = Measure.map (fun g => g*h) (rotations N) from
      (Haar.right h).map_eq.symm,integral_map (Haar.right h).measurable.aemeasurable
      ht.aestronglyMeasurable]
  simp only [together]

lemma law_mean (hf : Continuous f) :
    (∫ V, mean f V ∂law (Edge N)) = ∫ V, f V ∂law (Edge N) := by
  have hh : Continuous (Function.uncurry
      (fun g : Links (Lattice N) => fun V : GaugeField N => f (gaugeTransform g V))) :=
    hf.comp (Bulk.gauge_cont N)
  have hi := hh.integrable_of_hasCompactSupport (μ:=(rotations N).prod (law (Edge N)))
    (HasCompactSupport.of_compactSpace _)
  have he (g : Links (Lattice N)) :
      (∫ V, f (gaugeTransform g V) ∂law (Edge N)) = ∫ V, f V ∂law (Edge N) :=
    (gauge_preserves g).integral_comp (gauge_embedding g) f
  unfold mean
  rw [← integral_integral_swap hi]
  simp only [he,integral_const,probReal_univ,one_smul]

end ChargeLimit.OrbitPatch
