import ChargeLimit.Plaquettes.Weight

/-! Relate a translated family of physical row tests to the single integral estimated by the pivot identity. -/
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

def probe (w : SU2 → ℝ) (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4)
    (U : GaugeField (N*2)) := Real.log (1 + w (polygon b U y i j))

lemma polygon_cont (b : Bool) (x : Paper.Lattice N) (i j : Fin 4) :
    Continuous (fun V : GaugeField N => polygon b V x i j) := by
  cases b
  · exact turn_cont x i j
  exact doubled_cont _ _ _

lemma probe_cont (hw : Continuous w) (hn : ∀ g, 0 ≤ w g) (b : Bool)
    (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    Continuous (probe w b y i j) :=
  (continuous_const.add (hw.comp (polygon_cont _ _ _ _))).log fun _ =>
    (add_pos_of_pos_of_nonneg zero_lt_one (hn _)).ne'

lemma translated (b : Bool) (x : Paper.Lattice N) (U : GaugeField (N*2))
    (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    polygon b (move x U) y i j = polygon b U (y + fineDisplacement x) i j := by
  have h := frame_polygon b (Equiv.refl _) (fineDisplacement x) U y i j
  exact h

def aggregate (w : SU2 → ℝ) (b : Bool) (σ : Equiv.Perm (Fin 4))
    (y : Paper.Lattice (N*2)) (i : Fin 4) (U : GaugeField (N*2)) :=
  ∑ x ∈ rows N, probe w b y (σ i) (σ 0) (move (axes σ N x) U)

lemma aggregate_exp (hn : ∀ g, 0 ≤ w g) (b : Bool) (σ : Equiv.Perm (Fin 4))
    (y : Paper.Lattice (N*2)) (i : Fin 4) (U : GaugeField (N*2)) :
    Real.exp (aggregate w b σ y i U) = trial w b i (frame σ y U) := by
  rw [aggregate,Real.exp_sum,trial]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [probe,Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (hn _)),
    frame_polygon,even_place,translated]

end ChargeLimit.Plaquettes
