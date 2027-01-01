import ChargeLimit.Plaquettes.Doubled

/-! Both sizes, both orders of the axes and every fine translate, in the massless gauge law. -/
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

lemma scale_nn (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β) :
    0 ≤ scale H N β := (Bulk.action_bound H N hc hb).1.trans (Bulk.action_bound H N hc hb).2

theorem all_upper (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (b : Bool) (y : Paper.Lattice (N*2)) (h : i ≠ j) :
    mean β c (variance 1 b y i j) ≤ 8 * scale H N β := by
  cases b
  · exact (upper H hc hb 0 y h).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (scale_nn H N hc hb))
  have he := (Bulk.action_bound H N hc hb).2
  have hs : ∀ i j : Fin 4, i < j → mean β c (variance 1 true y i j) ≤ 8 * scale H N β :=
    fun _ _ hij => (pack β hc (variance_cont _ _ _ _ _) (doubled_pack y hij)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))
  rcases lt_or_gt_of_ne h with hh|hh
  · exact hs _ _ hh
  rw [show variance 1 true y i j = variance 1 true y j i from funext fun U => reversed y U i j]
  exact hs _ _ hh

def ceiling (H : Estimates c) (R : ℝ) := 16 * (2 * H.K + 72 * Real.log 2 + 1 + 6*R)

lemma ceiling_pos (H : Estimates c) (h : 0 ≤ R) : 0 < ceiling H R := by
  have h₁ := H.pos
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold ceiling
  positivity

theorem scaled_upper (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hl : Real.log β ≤ R * count N) (b : Bool) (y : Paper.Lattice (N*2)) (h : i ≠ j) :
    β * mean β c (variance 1 b y i j) ≤ ceiling H R := by
  have hv := Bulk.Vpos N
  have hp := (Bulk.half_beta H hb).1
  refine (mul_le_mul_of_nonneg_left (all_upper H hc hb b y h) hp.le).trans ?_
  rw [scale, Bulk.charge, ceiling]
  field_simp
  linarith only [hl]

end ChargeLimit.Plaquettes
