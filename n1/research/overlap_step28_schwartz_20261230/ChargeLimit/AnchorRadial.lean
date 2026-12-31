import ChargeLimit.AnchorFrame

/-! Radial stability follows from the positive diagonal mixed measurement. The two actions scale in opposite complex senses and have the same norm scaling. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

lemma radical {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| ≤ Real.sqrt |a^2-b^2| := by
  apply (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr
  rw [sq_abs]
  rcases le_total a b with hu|hu
  · nlinarith [neg_le_abs (a^2-b^2),mul_nonneg ha (sub_nonneg.mpr hu)]
  nlinarith [le_abs_self (a^2-b^2),mul_nonneg hb (sub_nonneg.mpr hu)]

lemma orient (z : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ ‖z-t‖ = |‖z‖-1| := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hp := Ordered.phase_unit hz
  refine ⟨star (Ordered.phase z),by rw [norm_star,hp],?_⟩
  rw [← one_mul ‖z - _‖,← hp,← norm_mul,mul_sub,Ordered.phase_mul hz,Ordered.phase_conj hz,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hp]

namespace Frame
variable {P : Frame H}

def tail (P : Frame H) : WithLp 2 (H × H) := WithLp.toLp 2 (P.aT,P.rT)

lemma Calibrated.pair_diff (h : P.Calibrated u) (x : Fit) :
    ‖P.pair x - P.pair (multiple x u • u)‖ = ‖miss x u 1‖ * ‖P.tail‖ := by
  have ha : P.act x - P.act (multiple x u • u) = miss x u 1 • P.aT := by
    simp only [act,Pi.smul_apply,smul_eq_mul,mul_smul,← smul_add]
    rw [shift,zero h x,zero_smul,zero_add]
  have hr : P.right x - P.right (multiple x u • u) = star (miss x u 1) • P.rT := by
    have he : P.right x - P.right (multiple x u • u) =
        star (miss x u 0) • P.rS + star (miss x u 1) • P.rT := by
      simp only [right,Pi.smul_apply,smul_eq_mul,miss,star_sub,star_mul',sub_smul,mul_smul]
      abel
    rw [he,zero h x,star_zero,zero_smul,zero_add]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖P.act x - P.act (multiple x u • u)‖ ^ 2 + ‖P.right x - P.right (multiple x u • u)‖ ^ 2 =
    ‖miss x u 1‖ ^ 2 * (‖P.aT‖ ^ 2 + ‖P.rT‖ ^ 2)
  rw [ha,hr,norm_smul,norm_smul,norm_star]
  ring

lemma Calibrated.radial (h : P.Calibrated u) (x : Fit) :
    |‖multiple x u‖ - 1| * ‖P.pair u‖ ≤
      ‖miss x u 1‖ * ‖P.tail‖ + Real.sqrt |P.energy x - P.energy u| := by
  rw [← abs_of_nonneg (norm_nonneg (P.pair u))]
  rw [← abs_mul,sub_mul,one_mul,← scale]
  refine (abs_sub_le _ ‖P.pair x‖ _).trans (add_le_add ?_ (radical (norm_nonneg _) (norm_nonneg _)))
  rw [abs_sub_comm,← h.pair_diff]
  exact abs_norm_sub_norm_le _ _

end Frame

end ChargeLimit.Stability
