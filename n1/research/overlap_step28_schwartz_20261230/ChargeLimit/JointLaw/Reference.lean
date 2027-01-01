import ChargeLimit.JointLaw.Chain

/-! Keep the exact product normalizer for the six independent reference plaquettes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

def tilt (β : ℝ) (F : Fan → ℝ) (X : Fan) := Real.exp (F X - β / 2 * total X)

def normalization (β : ℝ) (F : Fan → ℝ) := mass (tilt β F) / Gibbs.gaussian (β/2)^6

lemma tilt_cont (β : ℝ) (hf : Continuous F) : Continuous (tilt β F) :=
  (hf.sub (continuous_const.mul total_cont)).rexp

lemma tilt_pos (β : ℝ) (F : Fan → ℝ) (X : Fan) : 0 < tilt β F X := Real.exp_pos _

lemma mass_pos (hw : Continuous W) (hp : ∀ X, 0 < W X) : 0 < mass W :=
  integral_pos_of_integrable_nonneg_nonzero hw
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => (hp _).le) (hp 1).ne'

theorem zero (β : ℝ) : normalization β 0 = 1 := by
  have he : tilt β 0 = fun X => Real.exp (-(β/2)* Gibbs.distSq X (1:Fan)) := by
    funext X
    rw [tilt,Pi.zero_apply,zero_sub,neg_mul]
    rfl
  rw [normalization,he,mass,Gibbs.product,Haar.six,div_self (pow_pos (Plaquettes.gaussian_pos _) _).ne']

lemma log_norm (β : ℝ) (hf : Continuous F) :
    Real.log (normalization β F) =
      Real.log (mass (tilt β F)) - 6*Real.log (Gibbs.gaussian (β/2)) := by
  rw [normalization,Real.log_div (mass_pos (tilt_cont β hf) (tilt_pos _ _)).ne'
    (pow_pos (Plaquettes.gaussian_pos _) _).ne',Real.log_pow]
  norm_num

lemma log_mean (β : ℝ) (hc : IsCutoff c) (hf : Continuous F) (y : Paper.Lattice (N*2)) :
    mean β c (logRead (tilt β F) y) =
      mean β c (observe F y) - β/2 * mean β c (observe total y) := by
  have he : Continuous (fun U => β/2 * observe total y U) :=
    continuous_const.mul (observe_cont total_cont y)
  rw [← Plaquettes.const_mul,← Plaquettes.mean_sub β hc (observe_cont hf _) he]
  exact congrArg (mean (N:=N) β c) (funext fun U => Real.log_exp _)

end ChargeLimit.JointLaw
