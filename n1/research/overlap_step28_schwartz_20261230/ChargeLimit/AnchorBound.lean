import ChargeLimit.AnchorRadial

/-! A global error bound with an explicit condition number. It is valid arbitrarily far from the orbit and includes the zero trial. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

namespace Frame
variable (P : Frame H)

def first := 1 / ‖P.dT‖
def second := (P.first * ‖P.aT‖ + 1) / ‖P.b‖
def third (u : Fit) := (P.first * ‖P.tail‖ + 1) / ‖P.pair u‖
def bound (u : Fit) := P.first + P.second + P.third u * ‖u‖

omit [InnerProductSpace ℂ H] in
lemma first_nonneg : 0 ≤ P.first := by unfold first; positivity
omit [InnerProductSpace ℂ H] in
lemma second_nonneg : 0 ≤ P.second := by
  unfold second
  have := P.first_nonneg
  positivity

variable {P} {e : ℝ}

lemma Calibrated.bound_pos (h : P.Calibrated u) : 0 < P.bound u := by
  have ha : 0 < P.first := div_pos one_pos (norm_pos_iff.mpr h.active)
  have hb := P.second_nonneg
  unfold bound third
  positivity

lemma Calibrated.miss₁ (h : P.Calibrated u) (hd : ‖P.div x‖ ≤ e) :
    ‖miss x u 1‖ ≤ P.first * e := by
  rw [h.div_eq,norm_smul] at hd
  rw [first,div_mul_eq_mul_div,one_mul,le_div_iff₀ (norm_pos_iff.mpr h.active)]
  exact hd

lemma Calibrated.miss₂ (h : P.Calibrated u) (hd : ‖P.div x‖ ≤ e) (ha : ‖P.changeAt x‖ ≤ e) :
    ‖miss x u 2‖ ≤ P.second * e := by
  rw [second,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr h.visible),← norm_smul]
  have he : miss x u 2 • P.b = miss x u 1 • P.aT - P.changeAt x := by
    rw [h.variation_eq,sub_sub_cancel]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,add_mul,one_mul,mul_right_comm P.first]
  exact add_le_add (mul_le_mul_of_nonneg_right (h.miss₁ hd) (norm_nonneg _)) ha

lemma Calibrated.miss_scale (h : P.Calibrated u) (hd : ‖P.div x‖ ≤ e)
    (he : Real.sqrt |P.energy x - P.energy u| ≤ e) :
    |‖multiple x u‖-1| ≤ P.third u * e := by
  rw [third,div_mul_eq_mul_div,le_div_iff₀ h.norm_pos,add_mul,one_mul,mul_right_comm P.first]
  exact (h.radial x).trans (add_le_add (mul_le_mul_of_nonneg_right (h.miss₁ hd)
    (norm_nonneg _)) he)

lemma Calibrated.line (h : P.Calibrated u) (hd : ‖P.div x‖ ≤ e) (ha : ‖P.changeAt x‖ ≤ e) :
    ‖x - multiple x u • u‖ ≤ (P.first + P.second) * e := by
  have he := (norm_nonneg _).trans hd
  rw [add_mul]
  have hp := mul_nonneg P.first_nonneg he
  have hq := mul_nonneg P.second_nonneg he
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hp hq)).mpr
  intro i
  change ‖miss x u i‖ ≤ _
  fin_cases i
  · rw [show (⟨0,by decide⟩ : Fin 3) = 0 from rfl,zero h x,norm_zero]
    exact add_nonneg hp hq
  · exact (h.miss₁ hd).trans (le_add_of_nonneg_right hq)
  exact (h.miss₂ hd ha).trans (le_add_of_nonneg_left hp)

theorem Calibrated.estimate (h : P.Calibrated u) (hd : ‖P.div x‖ ≤ e)
    (ha : ‖P.changeAt x‖ ≤ e) (he : Real.sqrt |P.energy x - P.energy u| ≤ e) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ‖x - t • u‖ ≤ P.bound u * e := by
  obtain ⟨t,ht,hm⟩ := orient (multiple x u)
  have htri := dist_triangle x (multiple x u • u) (t • u)
  simp only [dist_eq_norm] at htri
  refine ⟨t,ht,htri.trans ?_⟩
  rw [← sub_smul,norm_smul,hm,bound,add_mul,mul_right_comm (P.third u)]
  exact add_le_add (h.line hd ha) (mul_le_mul_of_nonneg_right (h.miss_scale hd he) (norm_nonneg _))

end Frame

end ChargeLimit.Stability
