import XuGap.Sprint05ComplexGram

/-! Simultaneous block interpolation and cut deletion preserve the complex Gram bound. -/
open Finset
open scoped ComplexInnerProductSpace

namespace XuGap.Sprint05

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Type} [Fintype A] [DecidableEq A]

noncomputable def liftBlock (t : ℝ) (a : A) (z : E) : PiLp 2 (fun _ : Option A => E) :=
  (WithLp.equiv _ _).symm fun
    | none => (Real.sqrt t : ℂ) • z
    | some b => if b = a then (Real.sqrt (1-t) : ℂ) • z else 0

theorem scale_inner (s : ℝ) (hs : 0 ≤ s) (x y : E) :
    ⟪(Real.sqrt s : ℂ) • x, (Real.sqrt s : ℂ) • y⟫ = (s : ℂ) * ⟪x,y⟫ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hs]

theorem lift_inner (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : A) (x y : E) :
    ⟪liftBlock t a x, liftBlock t b y⟫ = ⟪x,y⟫ * (if a = b then 1 else (t:ℂ)) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  simp only [liftBlock, WithLp.equiv_symm_pi_apply]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · rw [if_pos rfl, scale_inner t ht]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab, scale_inner _ h, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · rw [if_neg hab, if_neg hab, inner_zero_right]
      ring
  · intro i _ hi
    rw [if_neg hi, inner_zero_left]

theorem lift_norm (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (a : A) (x : E) :
    ‖liftBlock t a x‖ = ‖x‖ := by
  have h := lift_inner t ht ht' a a x x
  rw [if_pos rfl, mul_one] at h
  have he := congrArg Complex.re h
  have hsq : ‖liftBlock t a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact he
  nlinarith [norm_nonneg (liftBlock t a x), norm_nonneg x]

theorem masked_gram_bound {K : Type} {n : ℕ} (S : Finset K)
    (l r : K → Fin n → A) (t : K → ℝ) (ht : ∀ k ∈ S, 0 ≤ t k ∧ t k ≤ 1)
    (x y : Fin n → E) :
    ‖(Matrix.of fun i j => ⟪x i,y j⟫ *
        ∏ k ∈ S, if l k i = r k j then 1 else (t k : ℂ)).det‖ ≤
        (∏ i, ‖x i‖) * ∏ j, ‖y j‖ := by
  classical
  induction S using Finset.induction_on generalizing E with
  | empty => simpa using complex_gram_bound x y
  | @insert k S hk ih =>
    obtain ⟨h0,h1⟩ := ht k (mem_insert_self _ _)
    have h := ih (fun a ha => ht a (mem_insert_of_mem ha))
      (fun i => liftBlock (t k) (l k i) (x i)) (fun j => liftBlock (t k) (r k j) (y j))
    simp only [lift_inner _ h0 h1, lift_norm _ h0 h1, mul_assoc] at h
    simp only [prod_insert hk]
    exact h

end XuGap.Sprint05

#print axioms XuGap.Sprint05.scale_inner
#print axioms XuGap.Sprint05.lift_inner
#print axioms XuGap.Sprint05.lift_norm
#print axioms XuGap.Sprint05.masked_gram_bound
