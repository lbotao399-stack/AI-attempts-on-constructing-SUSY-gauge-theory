import Paper.Walk

/-! # Why omitting the seam sign is harmless for an odd cell

No factorization of the signs into coordinate directions is needed.
The sum of 81 arbitrary signs is odd. -/

namespace Paper.Center
noncomputable section

private lemma odd (z : (Fin 4 → Fin 3) → ℤ) (h : ∀ d, z d=1 ∨ z d= -1) :
    (1:ℝ) ≤ |∑ d, (z d:ℝ)| := by
  have m : ∑ d, z d ≡ ∑ _ : Fin 4 → Fin 3, (1:ℤ) [ZMOD 2] := by
    apply Int.ModEq.sum
    intro d _
    rcases h d with e|e <;> rw [e]
    decide
  have n : ∑ d, z d≠0 := by
    intro e
    rw [e] at m
    norm_num [Fintype.card_fun,Int.ModEq] at m
  rw [← Int.cast_sum,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs n

private lemma weighted {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x+y‖^2 ≤ 25*‖x‖^2+25/24*‖y‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by nlinarith [sq_nonneg (24*‖x‖-‖y‖)])

/-- Estimate one unsigned row against signed transport errors.
The coefficient of the actual block map is 1/9. -/
theorem odd_row {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : (Fin 4 → Fin 3) → E) (u : E) (z : (Fin 4 → Fin 3) → ℤ)
    (h : ∀ d, z d=1 ∨ z d= -1) :
    ∑ d, ‖v d‖^2 ≤ 180000 * ‖(1/9:ℝ) • ∑ d, v d‖^2 +
      7200 * ∑ d, ‖v d-(z d:ℝ) • u‖^2 := by
  let e := fun d => v d-(z d:ℝ) • u
  have l : ‖u‖ ≤ ‖∑ d, v d‖ + ∑ d, ‖e d‖ := by
    have a : (∑ d, (z d:ℝ)) • u=(∑ d, v d) - ∑ d, e d := by
      unfold e
      rw [Finset.sum_sub_distrib,sub_sub_cancel,Finset.sum_smul]
    calc
      _ ≤ |∑ d, (z d:ℝ)| * ‖u‖ := le_mul_of_one_le_left (norm_nonneg _) (odd z h)
      _ = ‖(∑ d, v d) - ∑ d, e d‖ := by rw [← a,norm_smul,Real.norm_eq_abs]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have t : ‖u‖^2 ≤ 25*‖∑ d, v d‖^2 + (25/24)*81*∑ d, ‖e d‖^2 := by
    have c := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun d => ‖e d‖)
    norm_num [Fintype.card_fun] at c
    refine (pow_le_pow_left₀ (norm_nonneg _) l 2).trans ?_
    nlinarith [sq_nonneg (24*‖∑ d, v d‖-∑ d, ‖e d‖)]
  have p : ∀ d, ‖v d‖^2 ≤ 25*‖e d‖^2+25/24*‖u‖^2 := by
    intro d
    have a := weighted (e d) ((z d:ℝ) • u)
    rw [show e d+(z d:ℝ) • u=v d from sub_add_cancel _ _] at a
    rcases h d with r|r <;> simpa [r] using a
  have b := Finset.sum_le_sum (s:=Finset.univ) fun d _ => p d
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul] at b
  change _ ≤ _ + 7200 * ∑ d, ‖e d‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/9)]
  push_cast at b
  have k : 0 ≤ ∑ d, ‖e d‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [sq_nonneg ‖∑ d, v d‖]

end
end Paper.Center
