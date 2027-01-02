import Paper.Supervariation

/-! # Uniqueness of the all-source Gaussian reading, including singular matrices

Use the right derivative of Paper.Duality throughout. No inverse of the
one-particle operator or of a vacuum amplitude occurs. -/
namespace Paper.Occupied
open Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma top_or_derivative (l : List n) :
    (∃ c : ℂ, word l = c • (Paper.top : Grass n)) ∨
    ∃ (p : n) (y : Grass n), word l = deriv p y := by
  by_cases h : ∀ p : n, p ∈ l
  · obtain ⟨y,hy⟩ := word_of_killed
      (List.nodup_ofFn.mpr (Fintype.equivFin n).symm.injective)
      (x := word l) (fun p _ => word_kill (h p))
    change word l = y * Paper.top at hy
    exact Or.inl ⟨_,hy.trans (kill_top y)⟩
  · obtain ⟨p,hp⟩ := not_forall.mp h
    have d := deriv_word hp (1 : Grass n)
    rw [one_mul,deriv_one,zero_mul,smul_zero] at d
    exact Or.inr ⟨p,word l * gen p,by rw [deriv_gen,if_pos rfl,d,zero_mul,sub_zero]⟩

theorem on_words (f g : Grass n →ₗ[ℂ] ℂ) (h : ∀ l, f (word l) = g (word l))
    (x : Grass n) : f x = g x := by
  have a : ∀ l, f (x * word l) = g (x * word l) := by
    induction x using grass_induction with
    | one => intro l; rw [one_mul,h]
    | add x y hx hy => intro l; rw [add_mul,map_add,map_add,hx,hy]
    | smul c x hx => intro l; rw [smul_mul_assoc,map_smul,map_smul,hx]
    | mul x p hx =>
      intro l
      rw [mul_assoc,← word_single,← word_append,hx]
  simpa [word] using a []

theorem integral_unique (f : Grass n →ₗ[ℂ] ℂ)
    (h : ∀ p x, f (deriv p x) = 0) (x : Grass n) :
    f x = f Paper.top * berezinOn x := by
  refine on_words f (f Paper.top • berezinOn) ?_ x
  intro l
  rw [LinearMap.smul_apply,smul_eq_mul]
  rcases top_or_derivative l with ⟨c,hc⟩|⟨p,y,hy⟩
  · rw [hc,map_smul,map_smul,berezin_top,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
  · rw [hy,h,berezin_deriv,mul_zero]

theorem gaussian_inverse (M : Matrix n n ℂ) : gaussianOn M * gaussianOn (-M) = 1 := by
  change grassExp (form M) * grassExp (form (-M)) = _
  rw [← Paper.exp_add (form_even M) (form_even (-M)) (form_body M) (form_body (-M)),
    ← form_add,add_neg_cancel]
  have e : form (0 : Matrix n n ℂ) = 0 := by simp [form]
  rw [e, grassExp, Finset.sum_range_succ']
  simp [zero_pow]

theorem gaussian_top (M : Matrix n n ℂ) : (Paper.top : Grass n) * gaussianOn M = Paper.top := by
  rw [top_kill]
  change body (gaussianOn M) • Paper.top = _
  rw [gaussianOn,map_sum,Finset.sum_range_succ']
  simp only [map_smul,map_pow,form_body]
  simp [zero_pow]

theorem gaussian_unique (M : Matrix n n ℂ) (f : Grass n →ₗ[ℂ] ℂ)
    (h : ∀ p x, f (deriv p x + x * slopeForm M p) = 0) (x : Grass n) :
    f x = f Paper.top * berezinOn (gaussianOn M * x) := by
  let g := f ∘ₗ LinearMap.mulRight ℂ (gaussianOn (-M))
  have d (p : n) : slopeForm (-M) p = -slopeForm M p := by
    rw [← deriv_form,← deriv_form]
    have e : form (-M) = -form M := by
      apply eq_neg_of_add_eq_zero_left
      rw [← form_add,neg_add_cancel]
      simp [form]
    rw [e,map_neg]
  have u (p : n) (y : Grass n) : g (deriv p y) = 0 := by
    have a := h p (y * gaussianOn (-M))
    rw [passes_gaussian (-M) p y,deriv_gaussian,d,mul_neg,mul_neg,
      ← mul_assoc,neg_add_cancel_comm] at a
    exact a
  have a := integral_unique g u (x * gaussianOn M)
  change f (x * gaussianOn M * gaussianOn (-M)) =
    f (Paper.top * gaussianOn (-M)) * berezinOn (x * gaussianOn M) at a
  rw [mul_assoc,gaussian_inverse,mul_one,gaussian_top,← gaussian_commute] at a
  exact a

theorem gaussian_iff (M : Matrix n n ℂ) (f : Grass n →ₗ[ℂ] ℂ) :
    (∀ p x, f (deriv p x + x * slopeForm M p) = 0) ↔
    ∀ x, f x = f Paper.top * berezinOn (gaussianOn M * x) := by
  refine ⟨gaussian_unique M f,?_⟩
  intro h p x
  have a := berezin_deriv p (x * gaussianOn M)
  rw [passes_gaussian M p x,deriv_gaussian,← gaussian_commute _ (deriv p x),← mul_assoc,
    ← gaussian_commute M x,mul_assoc,← mul_add] at a
  rw [h,add_comm,a,mul_zero]

end
end Paper.Occupied
