import ChargeLimit.Plaquettes.Fluctuation

/-! Normalize arbitrary continuous exponential tilts of a single-link thermal reference. -/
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

def tilt (β : ℝ) (f : SU2 → ℝ) (g : SU2) := Real.exp (f g) * kernel (β/2) g

def mass (β : ℝ) (f : SU2 → ℝ) := ∫ g, tilt β f g ∂haar

def normalization (β : ℝ) (f : SU2 → ℝ) := mass β f / Gibbs.gaussian (β/2)

def test (β : ℝ) (f : SU2 → ℝ) (g : SU2) := tilt β f g / normalization β f

variable {f : SU2 → ℝ}

lemma tilt_cont (β : ℝ) (hf : Continuous f) : Continuous (tilt β f) :=
  hf.rexp.mul (continuous_const.mul (Gibbs.continuous_chord.pow 2)).rexp

lemma tilt_pos (β : ℝ) (f : SU2 → ℝ) (g : SU2) : 0 < tilt β f g :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma mass_pos (β : ℝ) (hf : Continuous f) : 0 < mass β f :=
  integral_pos_of_integrable_nonneg_nonzero (tilt_cont β hf)
    ((tilt_cont β hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => (tilt_pos _ _ _).le) (tilt_pos β f 1).ne'

lemma gaussian_pos (s : ℝ) : 0 < gaussian s :=
  integral_pos_of_integrable_nonneg_nonzero
    (continuous_const.mul (Gibbs.continuous_chord.pow 2)).rexp
    (Gibbs.kernel_int s) (fun _ => (Real.exp_pos _).le)
    (show kernel s 1 ≠ 0 from (Real.exp_pos _).ne')

lemma normalization_pos (β : ℝ) (hf : Continuous f) : 0 < normalization β f :=
  div_pos (mass_pos β hf) (gaussian_pos _)

lemma test_cont (β : ℝ) (hf : Continuous f) : Continuous (test β f) :=
  (tilt_cont β hf).div_const _

lemma test_nn (β : ℝ) (hf : Continuous f) (g : SU2) : 0 ≤ test β f g :=
  (div_pos (tilt_pos _ _ _) (normalization_pos _ hf)).le

lemma test_mass (β : ℝ) (hf : Continuous f) :
    (∫ g, test β f g ∂haar) = Gibbs.gaussian (β/2) := by
  unfold test
  rw [integral_div,← mass,normalization]
  have hp := mass_pos β hf
  have hg := gaussian_pos (β/2)
  field_simp

end ChargeLimit.Plaquettes
