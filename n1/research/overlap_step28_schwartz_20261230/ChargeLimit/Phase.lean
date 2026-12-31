import ChargeLimit.ChooseFit

/-! Fix the common phase by requiring the transformation coefficient
to be positive real. This preserves the pointwise minimum norm. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.Ordered
open Physical Monomials

lemma combine_rotate (k : Kind) (s : Fin 5 → ℂ) (a : ℂ) (ha : a * star a = 1)
    (z y w t : ℂ) :
    Monomials.combine k s (a*z) (a*y) (a*w) t =
      (match k with | .linear => a | .pure => a*a | .mixed => 1) * Monomials.combine k s z y w t := by
  cases k
  · simp only [Monomials.combine]; ring
  · simp only [Monomials.combine]; ring
  · have hm (u v : ℂ) : a*u*star (a*v) = u*star v := by
      rw [star_mul]
      calc
        _ = a * star a * (u * star v) := by ring
        _ = _ := by rw [ha,one_mul]
    simp only [Monomials.combine,hm,one_mul]

def phase (w : ℂ) : ℂ := star w / ‖w‖

lemma phase_mul {w : ℂ} (hw : w ≠ 0) : phase w * w = (‖w‖ : ℂ) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  rw [phase,div_mul_eq_mul_div,mul_comm (star w),Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow, sq,mul_div_cancel_right₀ _ hn]

lemma phase_unit {w : ℂ} (hw : w ≠ 0) : ‖phase w‖ = 1 := by
  rw [phase,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr hw)]

lemma phase_conj {w : ℂ} (hw : w ≠ 0) : phase w * star (phase w) = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit hw]
  norm_num

def normalize (x : Fit) : Fit := phase (x 2) • x

lemma normalize_measurable : Measurable normalize := by
  unfold normalize phase
  fun_prop

lemma normalized (x : Fit) (hw : x 2 ≠ 0) :
    normalize x 2 = (‖x 2‖ : ℂ) ∧ ‖normalize x‖ = ‖x‖ :=
  ⟨phase_mul hw,by rw [normalize,norm_smul,phase_unit hw,one_mul]⟩

variable (B : TestFamily)

theorem normalize_zero {a : Measurements B} {x : Fit} (hw : x 2 ≠ 0) (h : zero B a x) :
    zero B a (normalize x) := by
  obtain ⟨he,hr⟩ := h
  constructor
  · simp only [energy,normalize,Pi.smul_apply,smul_eq_mul,combine_rotate _ _ _ (phase_conj hw),
      one_mul]
    exact he
  · intro q
    specialize hr q
    simp only [row,normalize,Pi.smul_apply,smul_eq_mul,combine_rotate _ _ _ (phase_conj hw)]
    rw [show Monomials.combine (Moment.kind q.1.val.2.2) (a.1 q) (x 0) (x 1) (x 2) 1 = 0 from hr,
      mul_zero]

include B in
theorem normalize_laws {R : QuantumTheory} {W : IsWightman R} (hi : Interacting R)
    {x : Fit} (h : laws W x) : laws W (normalize x) :=
  (sector_zero B W hi _).mp (normalize_zero B h.w_ne ((sector_zero B W hi x).mpr h))

end ChargeLimit.Ordered
