import Paper.GluinoGap

/-! # A linear energy comparison between overlap and Wilson differences

Keep the identity term of the Wilson operator in the mixed product.
Each of the four remaining summands has exactly the norm of one
covariant difference. No inverse of the massless matrix is needed. -/
namespace Paper.Center
open Matrix YM.CF
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
attribute [local instance] opCStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (W : WilsonFrame n) (x : n → ℂ)

theorem increment (i : Fin 4) :
    sq (W.inc i *ᵥ x) = sq ((1-W.T i) *ᵥ x) ∧
    2 * form' (W.inc i) x = sq ((1-W.T i) *ᵥ x) := by
  have e : star (W.inc i) * W.inc i = star (1-W.T i) * (1-W.T i) := by
    rw [W.self_inc, W.star_inc, WilsonFrame.inc, W.lap_factor]
    module
  have a := congrArg (fun A => form' A x) e
  simp only [form_square] at a
  have b := congrArg (fun A => form' A x) (W.self_inc i)
  simp only [form_square,form'_add,form_star] at b
  exact ⟨a,by linarith⟩

lemma mixed (A : Matrix n n ℂ) (i : Fin 4) :
    form' (star A * W.inc i) x ≤
      4*sq (A *ᵥ x) + sq ((1-W.T i) *ᵥ x)/16 := by
  rw [form_mul,← (increment W x i).1]
  refine (cross_bound' _ _).trans ?_
  have t := sq_nonneg (8*√(sq (A *ᵥ x))-√(sq (W.inc i *ᵥ x)))
  nlinarith [Real.sq_sqrt (sq_nonneg' (A *ᵥ x)), Real.sq_sqrt (sq_nonneg' (W.inc i *ᵥ x))]

variable [Nonempty n] (s : Safe W.H)
include s

lemma absolute_lower {c : ℝ} (h : 0 ≤ c) (g : c^2 • (1 : Op n) ≤ W.H^2) :
    c • (1 : Op n) ≤ polarity W.H * W.H := by
  obtain ⟨U,d,t⟩ := spectral_exists W.H s.self
  have u := s
  rw [t] at u
  rw [t,polarity_spectral U d u,spectral_mul,← spectral_one U,spectral_smul,spectral_le]
  rw [t,spectral_pow,← spectral_one U,spectral_smul,spectral_le] at g
  intro i
  have a := g i
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.pow_apply,Pi.mul_apply] at a ⊢
  unfold signRoles
  split_ifs with p
  · rw [one_mul]
    nlinarith
  · rw [neg_one_mul]
    nlinarith [not_lt.mp p]

/-- Preserve the subtractive overlap term. One sixteenth of
each directional error is moved back to the left. -/
theorem polar_energy {c : ℝ} (h : 0 ≤ c) (g : c^2 • (1 : Op n) ≤ W.H^2) :
    ∑ i, sq ((1-W.T i) *ᵥ x) ≤ (8/3)*(1-c)*sq x + 80*sq (W.overlap *ᵥ x) := by
  have a : form' W.overlap x = sq (W.overlap *ᵥ x) := by
    have t := congrArg (fun A => form' A x) (overlap_real W s)
    simp only [form'_add,form_smul,form_star,form_square] at t
    linarith
  have b : polarity W.H*W.H = (2:ℝ) • (star W.overlap*W.H0) - W.H0 := by
    have i := W.chirSA.star_eq
    have j := s.polar_star.star_eq
    unfold WilsonFrame.overlap
    simp only [star_smul,star_trivial,star_add,star_one,star_mul,i,j,smul_mul_assoc,add_mul,one_mul,smul_smul]
    rw [WilsonFrame.H,← mul_assoc]
    module
  have e : W.H0 = ∑ i, W.inc i - 1 := by rw [WilsonFrame.H0,sub_eq_add_neg,add_comm]
  have t := form_mono (absolute_lower W s h g) x
  rw [b,e,form_smul,form_one,form_sub,form_smul,mul_sub,mul_one,form_sub,form_star,a,
    form_sub,form_one,Finset.mul_sum,form_sum,form_sum] at t
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mixed W x W.overlap i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div] at p
  have q := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (increment W x i).2)
  rw [← Finset.mul_sum] at q
  push_cast at p
  linarith

end
end Paper.Center
