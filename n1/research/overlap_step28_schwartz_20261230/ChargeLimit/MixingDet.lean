import ChargeLimit.MixingRelative

/-! A two-probe determinant bound which is uniform in the mixing ratio, including arbitrarily large ratios. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Mixing
variable {ι : Type*} {l : Filter ι} {r x y : ι → ℂ} {s t z : ℂ}

def det (a b c d : ℂ) := a*d - c*b

theorem det_bound (r a b c d : ℂ) :
    ‖det a b c d‖ ≤
      ‖relative r a b‖ * (‖c‖ + ‖d‖) + ‖relative r c d‖ * (‖a‖ + ‖b‖) := by
  have hx : det a b c d = (a+r*b)*d - (c+r*d)*b := by unfold det; ring
  have hy : r * det a b c d = (c+r*d)*a - (a+r*b)*c := by unfold det; ring
  have he := (congrArg norm hx).trans_le (norm_sub_le _ _)
  have hf := (congrArg norm hy).trans_le (norm_sub_le _ _)
  simp only [norm_mul] at he hf
  simp only [relative,norm_div,norm_size,div_mul_eq_mul_div,← add_div]
  rw [le_div_iff₀ (positive r),size]
  linarith

lemma det_small (r a b c d : ℂ) {δ : ℝ}
    (ha : ‖relative r a b‖ < δ) (hc : ‖relative r c d‖ < δ) :
    ‖det a b c d‖ ≤ δ * ((‖a‖+‖b‖) + (‖c‖+‖d‖)) := by
  apply (det_bound r a b c d).trans
  rw [add_comm (‖a‖ + ‖b‖),mul_add δ]
  exact add_le_add (mul_le_mul_of_nonneg_right ha.le (by positivity))
    (mul_le_mul_of_nonneg_right hc.le (by positivity))

end ChargeLimit.Mixing
