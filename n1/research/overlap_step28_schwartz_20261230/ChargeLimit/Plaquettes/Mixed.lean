import ChargeLimit.Plaquettes.Product

/-! Exact product law for the deformed integrand. No independence after Wilson or Pfaffian weighting is assumed. -/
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

def mixed (s : ℝ) (w : SU2 → ℝ) (b : Bool) (i : Fin 4) (U : GaugeField (N*2)) :=
  ∏ e ∈ pivots (N*2), factor s w b i e U

lemma mixed_cont (s : ℝ) (hw : Continuous w) (b : Bool) (i : Fin 4) (N : ℕ+) :
    Continuous (mixed (N:=N) s w b i) :=
  continuous_finsetProd _ fun e _ => factor_cont s hw b i e

theorem integral_mixed (s : ℝ) (hw : Continuous w) (b : Bool) (hi : i ≠ 0) (N : ℕ+) :
    (∫ U, mixed s w b i U ∂gaugeMeasure (N*2)) =
      (Gibbs.gaussian s + ∫ g, w g ∂haar)^(3 * (vertices (N*2)).card) := by
  rw [← Bulk.number]
  refine Bulk.peel (F:=factor s w b i) id rank (fun e _ => factor_cont s hw b i e)
    (fun _ he => one_factor s hw b hi he) ?_
  intro e he f hf hne ho U z
  rw [id_eq,factor,factor,Bulk.square_fixed he hf hne ho,
    select_fixed hi b he hf hne ho]

end ChargeLimit.Plaquettes
