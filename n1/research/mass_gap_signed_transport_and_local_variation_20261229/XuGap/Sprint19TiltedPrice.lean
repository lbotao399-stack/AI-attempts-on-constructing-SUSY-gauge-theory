import XuGap.Sprint19LogMass

/-!
# A signed comparison with separate exponential envelopes

Descale both maps at inverse coupling b. We only compare their raw
difference with the smaller of the two damping factors. The price for
changing a damping factor uses the smaller of the two densities.
-/

noncomputable section
namespace XuGap.Sprint19
open Real MeasureTheory

theorem smaller_log_gap {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    min p q * |log p - log q| ≤ |p - q| := by
  rcases le_total q p with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (log_le_log hq h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_gap hp hq
  · rw [min_eq_left h, abs_sub_comm, abs_sub_comm p,
      abs_of_nonneg (sub_nonneg.mpr (log_le_log hp h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_gap hq hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bounded_split {p q M : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f g : E} (hf : ‖f‖ ≤ M) (hg : ‖g‖ ≤ M) :
    ‖p • f - q • g‖ ≤ M * |p - q| + min p q * ‖f - g‖ := by
  have le {v w : E} {r s : ℝ} (hs : 0 < s) (h : s ≤ r) (hv : ‖v‖ ≤ M) :
      ‖r • v - s • w‖ ≤ M * |r - s| + min r s * ‖v - w‖ := by
    rw [show r • v - s • w = (r - s) • v + s • (v - w) by
      rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hs.le,
      min_eq_right h, mul_comm M]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) _
  rcases le_total q p with h | h
  · exact le hq h hf
  · rw [norm_sub_rev, abs_sub_comm, min_comm, norm_sub_rev f]
    exact le hp h hg

theorem damped_split {u v M N : ℝ} (hu : 0 < u) (hv : 0 < v)
    {f g : E} (hf : u * ‖f‖ ≤ M) (hg : v * ‖g‖ ≤ M)
    (hd : min u v * ‖f - g‖ ≤ N) :
    ‖u • f - v • g‖ ≤ M * |log u - log v| + N := by
  have le {x y : E} {r s : ℝ} (hs : 0 < s) (h : s ≤ r)
      (hx : r * ‖x‖ ≤ M) (hr : min r s * ‖x - y‖ ≤ N) :
      ‖r • x - s • y‖ ≤ M * |log r - log s| + N := by
    have hp := hs.trans_le h
    have hn := sub_nonneg.mpr (log_le_log hs h)
    rw [min_eq_right h] at hr
    rw [show r • x - s • y = (r - s) • x + s • (x - y) by
      rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h),
      Real.norm_of_nonneg hs.le, abs_of_nonneg hn]
    apply add_le_add _ hr
    have ht : r - s ≤ r * (log r - log s) := by linarith only [log_gap hs hp]
    refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hx hn
  rcases le_total v u with h | h
  · exact le hv h hf hd
  · rw [norm_sub_rev, abs_sub_comm]
    rw [min_comm, norm_sub_rev] at hd
    exact le hu h hg hd

namespace Chart
variable {I : Type*} [Fintype I] [DecidableEq I]
  (A P : Chart I) {a b L : ℝ}

theorem damp_identity (ha : 0 < a) (hb : 0 < b) (x : I → ℝ) :
    A.pdf a x = (√(a / b)) ^ Fintype.card I * (A.pdf b x * A.weight (a - b) x) := by
  have hm := A.mass_pos ha
  have hr := Real.sqrt_pos.mpr (div_pos ha hb)
  have h : A.weight a x = A.weight b x * A.weight (a - b) x := by
    unfold weight
    rw [← exp_add]
    congr 1
    ring
  unfold pdf
  rw [A.dilation ha hb, h]
  field_simp
  ring

theorem damp_change (hb : 0 < b) (hba : b ≤ a)
    (hl : |log (A.mass b) - log (P.mass b)| ≤ L) (x : I → ℝ) :
    min (A.pdf b x) (P.pdf b x) * |log (A.weight (a - b) x) - log (P.weight (a - b) x)| ≤
      (a - b) / b * (|A.pdf b x - P.pdf b x| + A.pdf b x * L) := by
  have hp := A.pdf_pos hb x
  have hq := P.pdf_pos hb x
  have hr := div_nonneg (sub_nonneg.mpr hba) hb.le
  have e : log (A.weight (a - b) x) - log (P.weight (a - b) x) =
      (a - b) / b * ((log (A.pdf b x) - log (P.pdf b x)) +
        (log (A.mass b) - log (P.mass b))) := by
    rw [A.log_pdf hb, P.log_pdf hb]
    unfold weight
    rw [log_exp, log_exp]
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg hr, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hr
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (le_min hp.le hq.le)).trans ?_
  rw [mul_add]
  exact add_le_add (smaller_log_gap hp hq) (mul_le_mul (min_le_left _ _) hl
    (abs_nonneg _) hp.le)

/-- All maps are evaluated on the same history. At a matched history,
the weighted difference only requires the smaller damping factor. -/
theorem damp_price (hb : 0 < b) (hba : b ≤ a)
    (hl : |log (A.mass b) - log (P.mass b)| ≤ L) (x : I → ℝ)
    {f g : E} {M N : ℝ} (hn : 0 ≤ N)
    (hf : A.weight (a - b) x * ‖f‖ ≤ M) (hg : P.weight (a - b) x * ‖g‖ ≤ M)
    (hd : min (A.weight (a - b) x) (P.weight (a - b) x) * ‖f - g‖ ≤ N) :
    ‖A.pdf b x • (A.weight (a - b) x • f) - P.pdf b x • (P.weight (a - b) x • g)‖ ≤
      M * (a / b * |A.pdf b x - P.pdf b x|) + (M * ((a - b) / b) * L + N) * A.pdf b x := by
  have hu : 0 < A.weight (a - b) x := exp_pos _
  have hv : 0 < P.weight (a - b) x := exp_pos _
  have hp := A.pdf_pos hb x
  have hq := P.pdf_pos hb x
  have hm := (mul_nonneg hu.le (norm_nonneg _)).trans hf
  refine (bounded_split hp hq (M := M)
    (f := A.weight (a - b) x • f) (g := P.weight (a - b) x • g)
    (by rwa [norm_smul, Real.norm_of_nonneg hu.le])
    (by rwa [norm_smul, Real.norm_of_nonneg hv.le])).trans ?_
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (damped_split hu hv hf hg hd)
    (le_min hp.le hq.le)) _).trans ?_
  rw [mul_add (min _ _), mul_left_comm (min _ _) M]
  refine (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left (A.damp_change P hb hba hl x) hm)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hn)) _).trans_eq ?_
  rw [show a / b = 1 + (a - b) / b by field_simp]
  ring

end Chart
end XuGap.Sprint19

#print axioms XuGap.Sprint19.smaller_log_gap
#print axioms XuGap.Sprint19.bounded_split
#print axioms XuGap.Sprint19.damped_split
#print axioms XuGap.Sprint19.Chart.damp_identity
#print axioms XuGap.Sprint19.Chart.damp_change
#print axioms XuGap.Sprint19.Chart.damp_price
