import ChargeLimit.ResponseMean
import ChargeLimit.ResponseScalar

/-! An exact second-order coefficient of the relative partition, continuous through zero. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

def correction (β t : ℝ) (F : Space N) :=
  D.q t F * D.slope β t F ^ 2 * ratioExp (D.increment β t F)

lemma correction_joint (β : ℝ) : Joint (D.correction β) :=
  (D.cutoff.cont.mul ((D.slope_joint β).cont.pow 2)).mul
    (ratioExp_cont.comp (D.increment_joint β).cont)

lemma decompose (β t : ℝ) (F : Space N) :
    D.q t F * Real.exp (D.increment β t F) =
      D.q t F * (1 + D.increment β t F) + t^2 * D.correction β t F := by
  rw [ratioExp_eq,correction,D.factor]
  ring

lemma add_correction (β t : ℝ) :
    D.relative β t = D.linearized β t + t^2 * mean β c (D.correction β t) := by
  have h : Continuous (fun F => t^2 * D.correction β t F) :=
    continuous_const.mul ((D.correction_joint β).slice t)
  rw [relative,funext (D.decompose β t),Laplace.add _ _ (D.lin_cont β t) h,Laplace.scale_mean]
  rfl

def coefficient (β t : ℝ) := D.error β t + mean β c (D.correction β t) / β

lemma coefficient_cont (β : ℝ) : Continuous (D.coefficient β) :=
  (D.continuous_error β).add ((continuous_mean (D.correction_joint β) β c).div_const β)

lemma exact_relative (hc : IsCutoff c) (hb : 0 < β) (t : ℝ) :
    D.relative β t = 1 + size β t * D.coefficient β t := by
  rw [D.add_correction,D.identity hc hb,coefficient,size]
  field_simp
  ring

theorem at_zero (hc : IsCutoff c) (hb : 0 < β) :
    Tendsto (fun t => Real.log (D.relative β t) / size β t) (𝓝[≠] 0)
      (𝓝 (D.coefficient β 0)) := by
  have h : Tendsto (D.coefficient β) (𝓝[≠] 0) (𝓝 (D.coefficient β 0)) :=
    ((D.coefficient_cont β).tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (size β) (𝓝[≠] 0) (𝓝 0) := by
    have he : Continuous (size β) := continuous_const.mul (continuous_id.pow 2)
    simpa only [size,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] using
      (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hh := hs.mul h
  rw [zero_mul] at hh
  have ht := h.mul (ratioLog_limit.comp hh)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  have hz : size β t ≠ 0 := mul_ne_zero hb.ne' (pow_ne_zero _ hn)
  rw [D.exact_relative hc hb,ratioLog_eq, mul_assoc, mul_div_cancel_left₀ _ hz]
  rfl

end Expansion

end ChargeLimit.Thermal
