import ChargeLimit.Plaquettes.Entropy

/-! A Gaussian centered at any given group element with a fixed one-link Haar budget, at every scale inside the thermal scale. -/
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

def width (β t : ℝ) := β * Real.exp t ^ 2
def deviation (z g : SU2) := ‖g.val - z.val‖^2
def spike (β t : ℝ) (z g : SU2) :=
  Real.exp (3*t - width β t / 2 * deviation z g)

lemma deviation_cont (z : SU2) : Continuous (deviation z) :=
  (continuous_subtype_val.sub continuous_const).norm.pow 2

lemma spike_cont (β t : ℝ) (z : SU2) : Continuous (spike β t z) :=
  (continuous_const.sub (continuous_const.mul (deviation_cont z))).rexp

lemma spike_nn (β t : ℝ) (z g : SU2) : 0 ≤ spike β t z g := (Real.exp_pos _).le

lemma spike_mass (β t : ℝ) (z : SU2) :
    (∫ g, spike β t z g ∂haar) = Real.exp t ^ 3 * Gibbs.gaussian (width β t / 2) := by
  rw [← Gibbs.centered _ z,← integral_const_mul,← Real.exp_nat_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [spike,deviation,← Real.exp_add]
  push_cast
  congr 1
  ring

lemma width_scale (hu : β*r^2 = 1) (t : ℝ) :
    width β t * (r / Real.exp t)^2 = 1 := by
  rw [width,div_pow]
  have he := Real.exp_pos t
  field_simp
  exact hu

end ChargeLimit.Plaquettes
