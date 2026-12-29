import XuGap.Sprint05PrimitiveMinor
import XuGap.Sprint05GramMasks

/-! A volume-independent bound on the actual passing permutation sum
for an arbitrary full sparse extraction and finitely many interpolations. -/
open Finset Equiv
open scoped ComplexInnerProductSpace Classical

namespace XuGap.Sprint05

variable {E A K V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype A] [DecidableEq A] {m : ℕ}

noncomputable def damped (S : Finset K) (l r : K → Fin m → A)
    (t : K → ℝ) (p q : Fin m → E) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ⟪p i,q j⟫ * ∏ k ∈ S, if l k i = r k j then 1 else (t k : ℂ)

theorem deleted_damped_bound (S : Finset K) (l r : K → Fin m → A)
    (t : K → ℝ) (ht : ∀ k ∈ S, 0 ≤ t k ∧ t k ≤ 1)
    (p q : Fin m → E) (x y : Fin m → V) (D : Finset (V → Bool)) :
    ‖(maskedMinor (damped S l r t p q) x y D).det‖ ≤
      (∏ i, ‖p i‖) * ∏ j, ‖q j‖ := by
  induction D using Finset.induction_on generalizing E with
  | empty => simpa [maskedMinor, damped] using masked_gram_bound S l r t ht p q
  | @insert c D hc ih =>
    let p' := fun i => liftBlock 0 (c (x i)) (p i)
    let q' := fun j => liftBlock 0 (c (y j)) (q j)
    have he : maskedMinor (damped S l r t p q) x y (insert c D) =
        maskedMinor (damped S l r t p' q') x y D := by
      ext i j
      simp only [maskedMinor, damped, Matrix.of_apply, prod_insert hc, p', q',
        lift_inner 0 le_rfl zero_le_one, Complex.ofReal_zero]
      ac_rfl
    rw [he]
    simpa only [p', q', lift_norm 0 le_rfl zero_le_one] using ih p' q'

variable [Fintype V] [DecidableEq V] {W : Type} [DecidableEq W]

theorem primitive_gram_bound {u v : W → V} {F : Finset W} (a b : V)
    (x y : Fin m → V) (h : Sparse u v F) (he : F.card + 2 = 2 * Fintype.card V)
    (hp : ∀ σ c, augmentedCount u v F a b x y σ c % 2 = 0)
    (S : Finset K) (l r : K → Fin m → A) (t : K → ℝ)
    (ht : ∀ k ∈ S, 0 ≤ t k ∧ t k ≤ 1) (p q : Fin m → E) :
    ‖∑ σ : Perm (Fin m), if Pass u v F a b x y σ
        then ((Perm.sign σ : ℤ) : ℂ) * ∏ j, damped S l r t p q (σ j) j else 0‖ ≤
        2 ^ (Fintype.card V - 1) * ((∏ i, ‖p i‖) * ∏ j, ‖q j‖) := by
  obtain ⟨C,hc,hm⟩ := primitive_minor (R := ℂ) a b x y h he hp
  rw [← hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ C.powerset, ((∏ i, ‖p i‖) * ∏ j, ‖q j‖) := by
      refine sum_le_sum fun D _ => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact deleted_damped_bound S l r t ht p q x y D
    _ ≤ _ := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
          (prod_nonneg fun _ _ => norm_nonneg _))

end XuGap.Sprint05

#print axioms XuGap.Sprint05.deleted_damped_bound
#print axioms XuGap.Sprint05.primitive_gram_bound
