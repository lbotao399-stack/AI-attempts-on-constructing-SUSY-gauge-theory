import ChargeLimit.Plaquettes.Moment

/-! A uniform lower bound of thermal order for the mean-square distance from any center, at bounded log temperature per cell. -/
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

lemma Resolution.estimate (H : Resolution c) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (ht : 0 ≤ t) (z : SU2) (b : Bool)
    (y : Paper.Lattice (N*2)) (hij : i ≠ j) :
    3*t - width β t / 2 * mean β c (variance z b y i j) ≤
      H.value + 12 * Real.log β / count N := by
  rw [← affine β hc (variance_cont _ _ _ _ _)]
  refine le_trans ?_ (H.bound hn hb ht z b y hij)
  exact mono β hc (continuous_const.sub (continuous_const.mul (variance_cont z b y i j)))
    (probe_cont (spike_cont _ _ _) (spike_nn _ _ _) _ _ _ _) fun U => probe_ge _ _ _ _

def cost (H : Resolution c) (R : ℝ) := H.value + 12*R

theorem lower (H : Resolution c) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hR : 0 ≤ R) (hl : Real.log β ≤ R * count N)
    (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) (hij : i ≠ j) :
    (Real.exp (cost H R + 1) ^ 2)⁻¹ ≤ β * mean β c (variance z b y i j) := by
  have hp := H.pos
  have he : 0 ≤ cost H R := by unfold cost; positivity
  have ht := H.estimate hc hn hb (by positivity : 0 ≤ cost H R + 1) z b y hij
  have hv : 12 * Real.log β / count N ≤ 12*R := by
    rw [div_le_iff₀ (Bulk.Vpos N)]
    linarith only [hl]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [width] at ht
  unfold cost at *
  linarith only [he,ht,hv]

end ChargeLimit.Plaquettes
