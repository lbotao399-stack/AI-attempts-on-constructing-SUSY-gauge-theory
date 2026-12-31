import ChargeLimit.AnchorPerturb

/-! A quantitative estimate in the canonical phase with positive real response. The comparison uses the norm of the true response in the denominator. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {t : ℂ} {d : ℝ}

lemma response_le (h : ‖x - t • u‖ ≤ d) : ‖x 2 - t*u 2‖ ≤ d :=
  (norm_le_pi_norm (x - t • u) 2).trans h

lemma variation_le (ht : ‖t‖ = 1) (h : ‖x - t • u‖ ≤ d) : |‖x 2‖-‖u 2‖| ≤ d := by
  have he := (abs_norm_sub_norm_le _ _).trans (response_le h)
  rwa [norm_mul,ht,one_mul] at he

lemma response_ne (ht : ‖t‖ = 1) (h : ‖x - t • u‖ ≤ d) (hd : d < ‖u 2‖) :
    x 2 ≠ 0 := by
  intro hz
  have he := variation_le ht h
  rw [hz,norm_zero,zero_sub,abs_neg,abs_norm] at he
  exact hd.not_ge he

lemma phase_gap (hw : u 2 ≠ 0) (ht : ‖t‖ = 1) (h : ‖x - t • u‖ ≤ d) (hx : x 2 ≠ 0) :
    ‖phase (x 2)*t - phase (u 2)‖ ≤ 2*d / ‖u 2‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr hw),← norm_mul,sub_mul,mul_assoc]
  have he := dist_triangle (phase (x 2) * (t * u 2)) (phase (x 2) * x 2) (phase (u 2) * u 2)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,phase_unit hx,one_mul,
    norm_sub_rev (t*u 2),phase_mul hx,phase_mul hw,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at he
  rw [phase_mul hw,two_mul]
  exact he.trans (add_le_add (response_le h) (variation_le ht h))

def factor (u : Fit) := 1 + 2 * ‖u‖ / ‖u 2‖

lemma factor_pos (u : Fit) : 0 < factor u := by unfold factor; positivity

theorem normalize_le (hw : u 2 ≠ 0) (ht : ‖t‖ = 1) (h : ‖x - t • u‖ ≤ d) (hd : d < ‖u 2‖) :
    x 2 ≠ 0 ∧ ‖Ordered.normalize x - Ordered.normalize u‖ ≤ factor u * d := by
  have hx := response_ne ht h hd
  have hs := phase_gap hw ht h hx
  refine ⟨hx,?_⟩
  have he := dist_triangle (Ordered.normalize x) (phase (x 2) • (t • u)) (Ordered.normalize u)
  simp only [dist_eq_norm] at he
  refine he.trans ?_
  unfold Ordered.normalize
  rw [← smul_sub,norm_smul,phase_unit hx,one_mul,smul_smul,← sub_smul,norm_smul]
  calc
    _ ≤ d + 2*d / ‖u 2‖ * ‖u‖ := add_le_add h (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _ = _ := by unfold factor; ring

end ChargeLimit.Stability
