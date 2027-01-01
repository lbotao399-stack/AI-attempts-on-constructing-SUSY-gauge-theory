import ChargeLimit.Plaquettes.Aggregate

/-! Bridge the independent pivots to the exponential moment in the original vacuum measure. -/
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
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

def numerator (K : Force.Collar c) (N : ℕ+) (β : ℝ) (w : SU2 → ℝ) :=
  pre K N β * (Gibbs.gaussian (β/2) + ∫ g, w g ∂haar) ^ (3*(vertices (N*2)).card)

lemma mean_exp (K : Force.Collar c) (hb : 0 < β) (hw : Continuous w)
    (hn : ∀ g, 0 ≤ w g) (b : Bool) (σ : Equiv.Perm (Fin 4))
    (a : Paper.Lattice (N*2)) (hi : i ≠ 0) :
    mean β c (fun U => Real.exp (aggregate w b σ a i U)) ≤
      numerator K N β w / fermionic N β c := by
  have hh := mixed_cont (β/2) hw b i N
  have hp := frame_preserving σ a
  have hi' : Continuous (fun U => pre K N β * mixed (β/2) w b i (frame σ a U)) :=
    continuous_const.mul (hh.comp (frame_cont _ _))
  have hm : (∫ U, mixed (β/2) w b i (frame σ a U) ∂gaugeMeasure (N*2)) =
      ∫ U, mixed (β/2) w b i U ∂gaugeMeasure (N*2) := by
    conv_rhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hh.aestronglyMeasurable]
  refine div_le_div_of_nonneg_right ?_ (Minor.comparison _ _ K.valid).1.le
  refine (integral_mono (integrable β K.valid (aggregate_cont hw hn b σ a i).rexp)
    (hi'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (compare K hb hn b σ a hi)).trans_eq ?_
  rw [integral_const_mul,hm,integral_mixed _ hw b hi,numerator]

end ChargeLimit.Plaquettes
