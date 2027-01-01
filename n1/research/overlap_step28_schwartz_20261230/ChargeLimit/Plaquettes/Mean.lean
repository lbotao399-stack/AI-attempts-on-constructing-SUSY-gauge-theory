import ChargeLimit.Plaquettes.Sites

/-! Monotonicity, finite sums and translation packing for continuous observables of the physical gauge law. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}

variable {f g : GaugeField (N*2) → ℝ}

lemma integrable (β : ℝ) (hc : IsCutoff c) (hf : Continuous f) :
    Integrable (fun U => f U * Contact.density β c U) (gaugeMeasure (N*2)) :=
  (hf.mul (Contact.density_continuous N β hc)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma mono (β : ℝ) (hc : IsCutoff c) (hf : Continuous f) (hg : Continuous g) (h : f ≤ g) :
    mean β c f ≤ mean β c g :=
  div_le_div_of_nonneg_right (integral_mono (integrable β hc hf) (integrable β hc hg)
    (fun U => mul_le_mul_of_nonneg_right (h U) (Contact.density_nonneg hc U)))
    (Minor.comparison N β hc).1.le

lemma nonneg (β : ℝ) (hc : IsCutoff c) (h : ∀ U, 0 ≤ f U) : 0 ≤ mean β c f :=
  div_nonneg (integral_nonneg (fun U => mul_nonneg (h U) (Contact.density_nonneg hc U)))
    (Minor.comparison N β hc).1.le

lemma const_mul (β a : ℝ) (c : SU2 → ℝ) (f : GaugeField (N*2) → ℝ) :
    mean β c (fun U => a * f U) = a * mean β c f := by
  simp only [mean,mul_assoc,integral_const_mul,mul_div_assoc]

lemma sum (β : ℝ) (hc : IsCutoff c) {I : Type} (s : Finset I)
    (F : I → GaugeField (N*2) → ℝ) (hh : ∀ i ∈ s, Continuous (F i)) :
    mean β c (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, mean β c (F i) := by
  simp only [mean,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i hi => integrable β hc (hh i hi)),Finset.sum_div]

def move (x : Paper.Lattice N) (U : GaugeField (N*2)) := translateGauge (fineDisplacement x) U

lemma move_cont (x : Paper.Lattice N) : Continuous (move x) :=
  continuous_pi fun e => continuous_apply (e.1+fineDisplacement x,e.2)

end ChargeLimit.Plaquettes
