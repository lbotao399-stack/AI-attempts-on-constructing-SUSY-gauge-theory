import ChargeLimit.Plaquettes.Peeling

/-! Integrate the sum of a fine Gaussian and a test on a possibly doubled square at every pivot. -/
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

def factor (s : ℝ) (w : SU2 → ℝ) (b : Bool) (i : Fin 4) (e : Edge (N*2))
    (U : GaugeField (N*2)) := kernel s (square e U) + w (select b i e U)

lemma factor_cont (s : ℝ) (hw : Continuous w) (b : Bool) (i : Fin 4) (e : Edge (N*2)) :
    Continuous (factor s w b i e) :=
  ((Bulk.kernel_cont s).comp (Bulk.square_cont e)).add (hw.comp (select_cont b i e))

lemma right (hw : Continuous w) (z : SU2) :
    (∫ g, w (g*z) ∂haar) = ∫ g, w g ∂haar := by
  conv_rhs =>
    rw [← (Haar.right_one z).map_eq,integral_map
      (Haar.right_one z).measurable.aemeasurable hw.aestronglyMeasurable]

lemma one_factor (s : ℝ) (hw : Continuous w) (b : Bool) (hi : i ≠ 0)
    (he : e ∈ pivots (N*2)) (U : GaugeField (N*2)) :
    (∫ g, factor s w b i e (changeAt e g U) ∂haar) =
      gaussian s + ∫ g, w g ∂haar := by
  have hh : Continuous (fun g : SU2 => kernel s (g * square e U)) :=
    (Bulk.kernel_cont _).comp (continuous_id.mul continuous_const)
  have ht : Continuous (fun g : SU2 => w (g * select b i e U)) :=
    hw.comp (continuous_id.mul continuous_const)
  simp only [factor,Bulk.square_pivot he,select_move hi b he]
  rw [integral_add (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),Bulk.moved,right hw]

end ChargeLimit.Plaquettes
