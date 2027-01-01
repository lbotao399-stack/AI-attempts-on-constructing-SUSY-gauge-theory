import ChargeLimit.ProbeDamping
import ChargeLimit.ProbeRaw

/-! All three background derivatives share one integrable bound. No differentiation of a Haar integral is involved. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}


namespace Constants
variable (J : Constants H)

lemma pay (hx : J.rate N * ‖X‖ ≤ 1) (hb : 0 < β)
    (hy : J.limit * (m N:ℝ) ≤ β * distSq Y 1) :
    Real.exp (J.B * (m N:ℝ)) * (6 * Real.exp (-β * phase Y X)) *
      Real.exp (β * distSq Y 1 / 3072)^3 ≤ factor * major J.R β Y := by
  unfold factor major
  rw [mul_left_comm _ (6:ℝ),mul_assoc (6:ℝ),mul_assoc (6:ℝ),
    exp_pow,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  unfold limit at hy
  push_cast
  linarith only [hy,mul_le_mul_of_nonneg_left (J.remain Y hx) hb.le,
    mul_nonneg hb.le (dist_nonneg Y 1)]

theorem tame (hx : J.rate N * ‖X‖ ≤ 1) (hb : 0 < β)
    (hN : J.limit * (m N:ℝ) ≤ β * J.G.r) (Y : Links (Free N)) :
    Jet (raw H β Y) X (price J.R β c Y) (J.rate N) := by
  have hd := (J.energy (Y:=Y) (J.le_one hx)).damped hb.le
  rcases le_total (β * distSq Y 1) (J.limit * (m N:ℝ)) with h|h
  · have hc := J.G.good J.near ((mul_le_mul_iff_right₀ hb).mp (h.trans hN)) (J.le_one hx)
      ((mul_le_mul_of_nonneg_right (J.bound N) (norm_nonneg _)).trans hx)
    refine (hc.mul hd).mono ?_ (J.within h)
    have hh := J.stability hx hb h
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 6)) (mul_nonneg (cutoff_nn _ _ _) (Real.exp_pos _).le))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (major_pos J.R β Y).le) factor_pos.le)
    rw [← raw_zero H,factor,raw,show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    exact le_of_eq (by ring)
  have hc := J.G.crude J.far Y (J.le_one hx)
  have he : 1 ≤ Real.exp (β * distSq Y 1 / 3072) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hb.le (dist_nonneg _ _)) (by norm_num))
  refine ((hc.mul hd).inflate he (zero_le_one.trans (J.large N)) (J.outside hb Y)).mono ?_ le_rfl
  exact (J.pay hx hb h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (int_nn β H.valid 1 Y)) factor_pos.le)

end Constants

end ChargeLimit.Laplace.Probe
