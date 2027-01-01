import ChargeLimit.ProbeScales

/-! Damping and derivative scales on the two parts of the physical Haar measure. -/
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

lemma remain (Y : Links (Free N)) (hx : J.rate N * ‖X‖ ≤ 1) :
    distSq Y 1 ≤ 256 * phase Y X := by
  have ht := Jet.oscillation (f:=phase Y) (x:=X)
    (fun z hz => J.energy (hz.trans (J.le_one hx)))
  have ha : 256*J.B*‖X‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (J.scale_ge.trans (J.rate_ge N)) (norm_nonneg X)).trans hx
  have hm := mul_le_mul_of_nonneg_right ha (dist_nonneg Y 1)
  linarith only [(abs_le.mp ht).1,hm,gap Y]

lemma stability (hx : J.rate N * ‖X‖ ≤ 1) (hb : 0 < β)
    (hy : β * distSq Y 1 ≤ J.limit * (m N:ℝ)) :
    Real.exp (-β * phase Y X) ≤ Real.exp 1 * Real.exp (-β * phase Y 0) := by
  have ht := Jet.oscillation (f:=phase Y) (x:=X)
    (fun z hz => J.energy (hz.trans (J.le_one hx)))
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hb.le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy J.bpos.le) (norm_nonneg X)
  have hk : J.B*J.limit ≤ J.scale := by unfold scale; linarith [J.b]
  have hs := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (m_pos N).le) (norm_nonneg X)).trans hx
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hh,hm,hs]

lemma within (hy : β * distSq Y 1 ≤ J.limit * (m N:ℝ)) :
    J.B * (m N:ℝ) + (1 + β*(J.B*distSq Y 1)) ≤ J.rate N := by
  unfold rate scale
  linarith only [mul_le_mul_of_nonneg_left hy J.bpos.le,m_one N,
    mul_pos J.bpos (m_pos N)]

lemma outside (hb : 0 < β) (Y : Links (Free N)) :
    J.B * (m N:ℝ) + (1 + β*(J.B*distSq Y 1)) ≤
      J.rate N * Real.exp (β * distSq Y 1 / 3072) := by
  let w := β * distSq Y 1
  have he : 1 ≤ Real.exp (w / 3072) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hb.le (dist_nonneg _ _)) (by norm_num))
  have hu : w ≤ 3072 * Real.exp (w / 3072) := by linarith [Real.add_one_le_exp (w / 3072)]
  have hv := le_mul_of_one_le_left (Real.exp_pos (w/3072)).le (m_one N)
  have hi := le_mul_of_one_le_right (mul_pos J.bpos (m_pos N)).le he
  have hk := mul_nonneg (mul_nonneg (mul_nonneg J.bpos.le
    ((by norm_num : (0:ℝ) ≤ 2048).trans J.lim)) (m_pos N).le) (Real.exp_pos (w/3072)).le
  change _ ≤ J.rate N * Real.exp (w/3072)
  rw [show β * (J.B * distSq Y 1) = J.B * w by unfold w; ring]
  unfold rate scale
  linarith only [hk,hi,hv,he,mul_le_mul_of_nonneg_left hu J.bpos.le,
    mul_le_mul_of_nonneg_left hv J.bpos.le]

end Constants

end ChargeLimit.Laplace.Probe
