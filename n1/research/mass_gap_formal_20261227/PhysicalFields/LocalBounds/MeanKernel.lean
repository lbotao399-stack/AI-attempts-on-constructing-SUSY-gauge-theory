import LocalBounds.BoostCover
import LocalBounds.Common

/-!
# The dilated cone average annihilates each fixed translation difference

The L¹ lemma is the dominated-convergence argument of
BoostCover.shift_L1, applied in Euclidean momentum coordinates
to a real spatial bump, without its low-pass normalization.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

open BoostCover (cone radius shift)

theorem Compose.cone_shift_L1 (p : Momentum → ℝ) (hc : Continuous p) (hi₀ : Integrable p) {u : ℕ → Momentum} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖p (x - u n) - p x‖) atTop (𝓝 0) := by
  let g := fun n x => ‖p (x - u n)‖ + ‖p x‖ - ‖p (x - u n) - p x‖
  have ht : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, ‖p x‖ + ‖p x‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖p x‖ + ‖p x‖) (fun n => ?_)
      (hi₀.norm.add hi₀.norm) ?_ ?_
    · exact (((hc.comp (continuous_id.sub continuous_const)).norm.add hc.norm).sub
        (((hc.comp (continuous_id.sub continuous_const)).sub hc).norm)).aestronglyMeasurable
    · intro n
      filter_upwards with x
      unfold g
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (norm_sub_le _ _))]
      linarith [norm_sub_norm_le (p (x - u n)) (p x)]
    · filter_upwards with x
      have hx : Tendsto (fun n => p (x - u n)) atTop (𝓝 (p x)) := by
        simpa using (hc.tendsto _).comp (tendsto_const_nhds (x := x) |>.sub hu)
      simpa [g] using ((hx.norm.add_const ‖p x‖).sub (hx.sub_const (p x)).norm)
  have e (n) : (∫ x, g n x) =
      (∫ x, ‖p x‖ + ‖p x‖) - ∫ x, ‖p (x - u n) - p x‖ := by
    have hi := hi₀.comp_sub_right (u n)
    unfold g
    have ha : Integrable (fun x => ‖p (x - u n)‖ + ‖p x‖) := hi.norm.add hi₀.norm
    have hb : Integrable (fun x => ‖p (x - u n) - p x‖) := (hi.sub hi₀).norm
    rw [integral_sub ha hb,
      integral_add hi.norm hi₀.norm,integral_add hi₀.norm hi₀.norm,
      integral_sub_right_eq_self (fun x => ‖p x‖)]
  simp_rw [e] at ht
  simpa using ht.const_sub (∫ x, ‖p x‖ + ‖p x‖)


def Compose.coneMean (f : Spacetime → ℂ) (n : ℕ) : ℂ :=
  ∫ x, cone.normed volume x • f (shift n x)

theorem Compose.mean_int {f : Spacetime → ℂ} (hf : Continuous f) (n : ℕ) :
    Integrable (fun x => cone.normed volume x • f (shift n x)) :=
  BoostCover.bump_integrable (g := fun x => f (shift n x)) (hf.comp (BoostCover.shift_cont n))

theorem Compose.mean_bound {f : Spacetime → ℂ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    ‖coneMean f n‖ ≤ C := by
  refine (norm_integral_le_of_norm_le
    ((cone.integrable_normed (μ := volume)).mul_const C) ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (cone.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (h _) (cone.nonneg_normed _)
  · rw [integral_mul_const,cone.integral_normed,one_mul]

theorem Compose.mean_add {f g : Spacetime → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    coneMean (fun x => f x + g x) n = coneMean f n + coneMean g n := by
  simp only [coneMean,smul_add]
  exact integral_add (mean_int hf n) (mean_int hg n)

theorem Compose.mean_sub {f g : Spacetime → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    coneMean (fun x => f x - g x) n = coneMean f n - coneMean g n := by
  simp only [coneMean,smul_sub]
  exact integral_sub (mean_int hf n) (mean_int hg n)

theorem Compose.mean_const (c : ℂ) (f : Spacetime → ℂ) (n : ℕ) :
    coneMean (fun x => c * f x) n = c * coneMean f n := by
  simp only [coneMean,← mul_smul_comm,integral_const_mul]

theorem Compose.mean_translate {f : Spacetime → ℂ} (hf : Continuous f)
    {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) (y : Spacetime) :
    Tendsto (fun n => coneMean (fun x => f (x+y)) n - coneMean f n) atTop (𝓝 0) := by
  let u (n : ℕ) := (BoostCover.radius n)⁻¹ • coordinates.symm y
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa using BoostCover.radius_grows.inv_tendsto_atTop.smul_const (coordinates.symm y)
  have hk := cone_shift_L1 (cone.normed volume) cone.continuous_normed cone.integrable_normed hu
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto
    (fun n => (∫ x, ‖cone.normed volume (x-u n) - cone.normed volume x‖) * C)
    atTop (𝓝 0) by simpa using hk.mul_const C)
  have eq (x : Momentum) : shift n (x-u n) + y = shift n x := by
    have hr : BoostCover.radius n ≠ 0 := by unfold BoostCover.radius; positivity
    simp only [shift,u,smul_sub,smul_inv_smul₀ hr,map_sub,ContinuousLinearEquiv.apply_symm_apply,
      sub_add_cancel]
  have hi := mean_int (f := fun x => f (x+y)) (hf.comp (continuous_id.add continuous_const)) n
  have ht := hi.comp_sub_right (u n)
  unfold coneMean
  rw [← integral_sub_right_eq_self _ (u n),← integral_sub ht (mean_int hf n)]
  have hp := (cone.integrable_normed (μ := volume))
  refine (norm_integral_le_of_norm_le
    (((hp.comp_sub_right (u n)).sub hp).norm.mul_const C) ?_).trans_eq (integral_mul_const _ _)
  filter_upwards with x
  rw [eq,← sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

#print axioms XuGap.Compose.cone_shift_L1
#print axioms XuGap.Compose.mean_int
#print axioms XuGap.Compose.mean_bound
#print axioms XuGap.Compose.mean_add
#print axioms XuGap.Compose.mean_sub
#print axioms XuGap.Compose.mean_const
#print axioms XuGap.Compose.mean_translate
end XuGap
