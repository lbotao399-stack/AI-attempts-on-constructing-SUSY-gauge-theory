import ChargeLimit.IntrinsicDecode
import ChargeLimit.Track

/-! A bounded encoding of one complex equation y = x u. It is
continuous even at x = 0 and does not use inverse observations.
The two terms are both bounded by one in norm. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Intrinsic
open Ordered Physical
open Coordinates (Stage nested nested_iff Track)
variable {ι : Type*} {l : Filter ι} {x y u v : ℂ} {f g : ι → ℂ}

def scale (x y : ℂ) : ℝ := 1 + ‖x‖^2 + ‖star x * y‖
def share (x y : ℂ) : ℝ := ‖x‖^2 / scale x y
def shareValue (x y : ℂ) : ℂ := star x * y / (scale x y : ℂ)

lemma scale_pos (x y : ℂ) : 0 < scale x y := by unfold scale; positivity

lemma share_nonneg (x y : ℂ) : 0 ≤ share x y :=
  div_nonneg (sq_nonneg _) (scale_pos x y).le

lemma share_pos (h : x ≠ 0) (y : ℂ) : 0 < share x y :=
  div_pos (pow_pos (norm_pos_iff.mpr h) _) (scale_pos x y)

lemma share_bound (x y : ℂ) : ‖share x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (share_nonneg x y),share,div_le_iff₀ (scale_pos x y)]
  unfold scale
  linarith [norm_nonneg (star x * y)]

lemma value_bound (x y : ℂ) : ‖shareValue x y‖ ≤ 1 := by
  rw [shareValue,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos x y),div_le_iff₀ (scale_pos x y)]
  unfold scale
  linarith [sq_nonneg ‖x‖]

lemma proportional (he : y = x * u) : shareValue x y = (share x y : ℂ) * u := by
  rw [shareValue,share,Complex.ofReal_div,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,Complex.star_def]
  rw [he]
  ring

lemma share_limits (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => share (f i) (g i)) l (𝓝 (share x y)) ∧
    Tendsto (fun i => shareValue (f i) (g i)) l (𝓝 (shareValue x y)) := by
  have hm := hf.star.mul hg
  have hd : Tendsto (fun i => scale (f i) (g i)) l (𝓝 (scale x y)) :=
    (tendsto_const_nhds.add (hf.norm.pow 2)).add hm.norm
  exact ⟨(hf.norm.pow 2).div hd (scale_pos x y).ne',
    hm.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hd)
      (Complex.ofReal_ne_zero.mpr (scale_pos x y).ne')⟩

end ChargeLimit.Intrinsic
