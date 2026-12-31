import ChargeLimit.EquationOverlap

/-! Differentiate the density before division. The zero-density case
uses the minimum of the nonnegative weight, in both directions. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O : GaugeField (N*2) → Grassmann N}

def flow (t : ℝ) := turn r (spot r e) a t

@[simp] lemma flow_zero (U : GaugeField (N*2)) : flow r e a 0 U = U := turn_zero _ _ _ _

def slopeWeight := diff r (spot r e) a (fun U => (w.density U : ℂ))

def score (U : GaugeField (N*2)) : ℝ :=
  _root_.deriv (fun t => Real.log (w.density (flow r e a t U))) 0

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

include hw in
lemma weight_deriv (U : GaugeField (N*2)) :
    HasDerivAt (fun t => (w.density (flow r e a t U) : ℂ)) (slopeWeight r w e a U) 0 :=
  diff_slope hw _ _ _ U LinearMap.id

include hw in
lemma weight_cont : Continuous (slopeWeight r w e a) :=
  diff_cont hw _ _ _ LinearMap.id

include hw in
lemma real_deriv (U : GaugeField (N*2)) :
    HasDerivAt (fun t => w.density (flow r e a t U)) (slopeWeight r w e a U).re 0 :=
  reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (weight_deriv r e a hw U)

include hw in
theorem weight_zero {U : GaugeField (N*2)} (hu : w.density U = 0) :
    slopeWeight r w e a U = 0 := by
  have m : IsLocalMin (fun t => w.density (flow r e a t U)) 0 :=
    Filter.Eventually.of_forall fun t => by simp only [flow_zero,hu]; exact w.nonneg _
  have d := real_deriv r e a hw U
  rw [(weight_deriv r e a hw U).unique d.ofReal_comp,m.hasDerivAt_eq_zero d,ofReal_zero]

include hw in
theorem undivided (U : GaugeField (N*2)) :
    (w.density U : ℂ) * score r w e a U = slopeWeight r w e a U := by
  by_cases h : w.density U = 0
  · rw [h,weight_zero r e a hw h]; simp
  have d := real_deriv r e a hw U
  have q := d.log (by simpa only [flow_zero] using h)
  simp only [flow_zero] at q
  rw [score,q.deriv,← ofReal_mul,mul_div_cancel₀ _ h]
  exact (weight_deriv r e a hw U).unique d.ofReal_comp |>.symm

lemma admitted {U : GaugeField (N*2)} (h : w.density U ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Regular (turn r e a t (fermionLinks U)) := by
  have k : ContinuousAt (fun t => w.density (flow r e a t U)) 0 :=
    (w.continuous.comp (turn_cont r _ _ _)).continuousAt
  filter_upwards [k.eventually_ne (y:=0) (by simpa only [flow_zero] using h)] with t ht
  rw [← transport]
  exact w.regular _ ht

end ChargeLimit.Equation
