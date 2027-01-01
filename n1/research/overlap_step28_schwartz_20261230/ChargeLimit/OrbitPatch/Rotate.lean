import ChargeLimit.OrbitPatch.Metric

/-! Gauge averaging on the torus and its basic continuity and invariance. -/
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

lemma together (g h : Links (Lattice N)) (V : GaugeField N) :
    gaugeTransform g (gaugeTransform h V) = gaugeTransform (g*h) V := by
  funext e
  simp only [gaugeTransform,Pi.mul_apply,mul_inv_rev,mul_assoc]

lemma close (V : GaugeField N) (g : Links (Lattice N)) :
    dist (gaugeTransform g V) 1 ≤ dist V 1 + 2 * dist g 1 := by
  refine (dist_pi_le_iff (by positivity)).mpr fun e => ?_
  change dist (_ * _ * _) (1:SU2) ≤ _
  rw [id_dist]
  have ht (x : Lattice N) : chord (g x) ≤ dist g 1 := by
    rw [← id_dist]
    exact dist_le_pi_dist g 1 x
  have hv : chord (V e) ≤ dist V 1 := by
    rw [← id_dist]
    exact dist_le_pi_dist V 1 e
  refine (Forest.su.mul ..).trans ?_
  rw [Forest.su.inv]
  exact (add_le_add ((Forest.su.mul ..).trans (add_le_add (ht _) hv)) (ht _)).trans_eq (by ring)

def mean (f : GaugeField N → ℝ) (V : GaugeField N) :=
  ∫ g, f (gaugeTransform g V) ∂rotations N

lemma mean_cont (hf : Continuous f) : Continuous (mean f) := by
  have hs : Continuous (fun p : GaugeField N × Links (Lattice N) =>
      gaugeTransform p.2 p.1) := by
    unfold gaugeTransform
    fun_prop
  have h : Continuous (Function.uncurry (fun V : GaugeField N =>
      fun g : Links (Lattice N) => f (gaugeTransform g V))) :=
    hf.comp hs
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=rotations N) h isCompact_univ

end ChargeLimit.OrbitPatch
