import ChargeLimit.WedgeRegions

/-! A quarter-turn path stays inside the ordered tube. At zero
height only the initial point can be on the boundary. -/
noncomputable section
open Paper Complex
open scoped Real
namespace ChargeLimit.Wedge
open Ordered
variable {k : ℕ} {b : Bool} {x : Points k} {ε θ : ℝ}

def angle (b : Bool) (θ : ℝ) := ((way b*θ:ℝ):ℂ)*I

lemma angle_cosh (b : Bool) (θ : ℝ) : cosh (angle b θ) = (Real.cos θ:ℂ) := by
  cases b <;> simp [angle,way,cosh_mul_I]

lemma angle_sinh (b : Bool) (θ : ℝ) :
    sinh (angle b θ) = ((way b*Real.sin θ:ℝ):ℂ)*I := by
  cases b <;> simp [angle,way,sinh_mul_I]

lemma angle_segment {s : ℂ} (hs : s ∈ segment ℝ (0:ℂ) (quarter b)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ π/2 ∧ s = angle b θ := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hs
  refine ⟨v*(π/2),by positivity,?_,?_⟩
  · exact mul_le_of_le_one_left (by positivity) (by linarith)
  · simp [angle,quarter,Complex.real_smul]
    ring

lemma imaginary_two (b : Bool) (θ ε : ℝ) (x : Points k) (i : Fin k) :
    (move (angle b θ) (shifted ε x) i 2).im = -(way b*Real.sin θ)*x i 3 := by
  simp [move,motion,angle_cosh,angle_sinh,-ofReal_sin,-ofReal_cos,shifted]

lemma imaginary_time (b : Bool) (θ ε : ℝ) (x : Points k) (i : Fin k) :
    (move (angle b θ) (shifted ε x) i 3).im =
      -(way b*Real.sin θ)*x i 2 - Real.cos θ * tick ε i := by
  simp [move,motion,angle_cosh,angle_sinh,-ofReal_sin,-ofReal_cos,shifted,tick]
  ring

lemma strict_path (hx : x ∈ region k b) (he : 0 ≤ ε)
    (ht : 0 ≤ θ) (ht' : θ ≤ π/2) (h : 0 < ε ∨ 0 < θ)
    {i j : Fin k} (hij : i < j) :
    let z := move (angle b θ) (shifted ε x)
    |(z i 2 - z j 2).im| < -(z i 3 - z j 3).im := by
  have hg : 0 ≤ tick ε i - tick ε j := by
    rcases he.eq_or_lt with e|e
    · simp [← e,tick]
    exact e.le.trans (gap e hij)
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨le_trans (by have := Real.pi_pos; linarith) ht,ht'⟩)
  have hs : Real.sin θ * |x i 3 - x j 3| <
      Real.sin θ * (way b*(x i 2 - x j 2)) + Real.cos θ * (tick ε i - tick ε j) := by
    rcases ht.eq_or_lt with e|e
    · subst θ
      have hp := h.resolve_right (lt_irrefl 0)
      simpa using hp.trans_le (gap hp hij)
    exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_left (hx i j hij)
      (Real.sin_pos_of_pos_of_lt_pi e (by linarith [Real.pi_pos]))) (mul_nonneg hc hg)
  have hn := Real.sin_nonneg_of_mem_Icc (show θ ∈ Set.Icc 0 π from
    ⟨ht,by linarith [Real.pi_pos]⟩)
  simp only [sub_im,imaginary_two,imaginary_time]
  rw [← mul_sub,abs_mul,abs_neg,abs_mul,show |way b| = 1 by cases b <;> simp [way],
    one_mul,abs_of_nonneg hn]
  exact hs.trans_eq (by ring)

lemma angle_inside (hx : x ∈ region k b) (he : 0 ≤ ε)
    (ht : 0 ≤ θ) (ht' : θ ≤ π/2) (h : 0 < ε ∨ 0 < θ) :
    move (angle b θ) (shifted ε x) ∈ tube k := by
  intro i j hij
  let z := move (angle b θ) (shifted ε x)
  have hd : |(z i 2 - z j 2).im| < -(z i 3 - z j 3).im :=
    strict_path hx he ht ht' h hij
  have hp := pow_lt_pow_left₀ hd (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs,neg_sq] at hp
  constructor
  · exact neg_pos.mp ((abs_nonneg _).trans_lt hd)
  change 0 < lorentzForm (fun μ => (z i μ - z j μ).im) (fun μ => (z i μ - z j μ).im)
  have h₀ (r : Fin k) : (z r 0).im = 0 := by simp [z,move,motion,shifted]
  have h₁ (r : Fin k) : (z r 1).im = 0 := by simp [z,move,motion,shifted]
  simp [lorentzForm,Fin.sum_univ_four,metric,h₀,h₁]
  simp only [sub_im] at hp
  nlinarith

theorem path_inside (hx : x ∈ region k b) (he : 0 < ε) :
    ∀ s ∈ segment ℝ (0:ℂ) (quarter b), move s (shifted ε x) ∈ tube k := by
  intro s hs
  obtain ⟨θ,ht,ht',rfl⟩ := angle_segment hs
  exact angle_inside hx he.le ht ht' (.inl he)

theorem end_inside (hx : x ∈ region k b) (he : 0 ≤ ε) :
    move (quarter b) (shifted ε x) ∈ tube k :=
  angle_inside hx he (half_pos Real.pi_pos).le le_rfl (.inr (half_pos Real.pi_pos))

lemma turn_inside (hx : x ∈ region k b) : turn b x ∈ tube k :=
  end_inside hx le_rfl

end ChargeLimit.Wedge
