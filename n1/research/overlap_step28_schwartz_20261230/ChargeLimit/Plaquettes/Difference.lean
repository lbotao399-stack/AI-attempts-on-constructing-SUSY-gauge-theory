import ChargeLimit.Plaquettes.Relative

/-! A tilted log test gives the variational difference up to half the scaled second moment. -/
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

lemma mean_sub (β : ℝ) (hc : IsCutoff c) {F G : GaugeField (N*2) → ℝ}
    (hf : Continuous F) (hg : Continuous G) :
    mean β c (fun U => F U - G U) = mean β c F - mean β c G := by
  simp only [mean,sub_mul]
  rw [integral_sub (integrable β hc hf) (integrable β hc hg),sub_div]

lemma constant (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    mean (N:=N) β c (fun _ => t) = t := by
  rw [mean,integral_const_mul,← fermionic,mul_div_cancel_right₀ _ (Minor.comparison N β hc).1.ne']

lemma log_test_ge (β : ℝ) {f : SU2 → ℝ} (hf : Continuous f) (g : SU2) :
    f g - β / 2 * chord g ^ 2 - Real.log (normalization β f) ≤
      Real.log (1 + test β f g) := by
  have hp := normalization_pos β hf
  have ht := tilt_pos β f g
  have hl := Real.log_le_log (div_pos ht hp) (le_add_of_nonneg_left zero_le_one)
  rw [Real.log_div ht.ne' hp.ne',tilt,Gibbs.kernel,Real.log_mul (Real.exp_pos _).ne'
    (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,neg_mul,← sub_eq_add_neg] at hl
  rw [← neg_mul] at hl
  exact hl

def reading (f : SU2 → ℝ) (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4)
    (U : GaugeField (N*2)) := f (polygon b U y i j)

theorem difference (β : ℝ) (hc : IsCutoff c) {f : SU2 → ℝ} (hf : Continuous f)
    (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    mean β c (reading f b y i j) - β / 2 * mean β c (variance 1 b y i j) -
        Real.log (normalization β f) ≤ mean β c (probe (test β f) b y i j) := by
  have hv := variance_cont 1 b y i j
  have he : Continuous (reading f b y i j) := hf.comp (polygon_cont b y i j)
  have hw : Continuous (fun U => β/2 * variance 1 b y i j U) := continuous_const.mul hv
  have hm : Continuous (fun U => reading f b y i j U - β/2 * variance 1 b y i j U) := he.sub hw
  rw [← const_mul,← mean_sub β hc he hw,← constant N β hc (Real.log _),
    ← mean_sub β hc hm (continuous_const (y:=Real.log (normalization β f)))]
  exact mono _ hc (hm.sub continuous_const)
    (probe_cont (test_cont β hf) (test_nn β hf) b y i j) fun U => log_test_ge β hf _

end ChargeLimit.Plaquettes
