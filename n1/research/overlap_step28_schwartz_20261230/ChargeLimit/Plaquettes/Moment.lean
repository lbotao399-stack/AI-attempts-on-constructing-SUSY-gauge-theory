import ChargeLimit.Plaquettes.Resolution

/-! Logarithmic probes exclude concentration at any prescribed link value. The lower bound is uniform in the center. -/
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

def variance (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4)
    (U : GaugeField (N*2)) := deviation z (polygon b U y i j)

lemma variance_cont (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    Continuous (variance z b y i j) :=
  (deviation_cont z).comp (polygon_cont _ _ _ _)

lemma affine (β : ℝ) (hc : IsCutoff c) {F : GaugeField (N*2) → ℝ}
    (hf : Continuous F) (s t : ℝ) :
    mean β c (fun U => s - t * F U) = s - t * mean β c F := by
  have hp := (Minor.comparison N β hc).1
  have hi := Contact.density_integrable N β hc
  rw [← const_mul]
  simp only [mean,sub_mul]
  rw [integral_sub (hi.const_mul s) (integrable β hc (f:=fun U => t*F U)
    (continuous_const.mul hf)),integral_const_mul,sub_div,← Minor.fermionic,
      mul_div_cancel_right₀ _ hp.ne']

lemma probe_ge (z g : SU2) (β t : ℝ) :
    3*t - width β t / 2 * deviation z g ≤ Real.log (1 + spike β t z g) := by
  have he := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_left
    (a:=spike β t z g) zero_le_one)
  rwa [spike,Real.log_exp] at he

end ChargeLimit.Plaquettes
