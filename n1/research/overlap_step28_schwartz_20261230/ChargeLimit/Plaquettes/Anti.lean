import ChargeLimit.Plaquettes.Probability

/-! Quantitative anti-concentration, uniform in the chosen fine or doubled plaquette, center and thermal subscale. -/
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
variable {z : SU2} {R : ℝ}

theorem anti (H : Resolution c) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (ht : 1 ≤ t) (z : SU2) (b : Bool)
    (y : Paper.Lattice (N*2)) (hij : i ≠ j) :
    2*t * prob β c (near β t z b y i j) ≤
      H.value + 12 * Real.log β / count N := by
  refine le_trans ?_ (H.bound hn hb (zero_le_one.trans ht) z b y hij)
  refine markov β hc (near_measurable _ _ _ _ _ _ _)
    (probe_cont (spike_cont _ _ _) (spike_nn _ _ _) _ _ _ _) ?_ ?_
  · exact fun U => Real.log_nonneg (le_add_of_nonneg_right (spike_nn _ _ _ _))
  intro U hu
  change width β t * deviation z (polygon b U y i j) ≤ 1 at hu
  refine le_trans ?_ (probe_ge z (polygon b U y i j) β t)
  linarith only [ht,hu]

lemma variance_fine (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    variance 1 false y i j = small y i j := rfl

lemma variance_coarse (x : Paper.Lattice N) (i j : Fin 4) :
    variance 1 true (fineSite x) i j = large x i j := by
  funext U
  rw [large,coarse]
  rfl

end ChargeLimit.Plaquettes
