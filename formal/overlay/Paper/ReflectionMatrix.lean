import Paper.ReflectionBounds

/-! # A real negative direction and stability under integration

Matrices are indexed by eight histories. An entrywise error of
9 / 10^8 after normalization still leaves a strictly negative form.
The error hypothesis is separate from the lattice estimate. -/
namespace Paper.ReflectionTest
open Finset
noncomputable section

def sign (j : Fin 8) : ℝ := (-1)^j.val

def kernel (i j : Fin 8) : ℝ :=
  sample (min (j-i).val (8-(j-i).val)) / sample 0

lemma parity (i j : Fin 8) : sign i * sign (i+j) = sign j := by
  unfold sign
  have h : ∀ k l : Fin 8, (-1:ℤ)^k.val * (-1:ℤ)^(k+l).val = (-1:ℤ)^l.val := by
    decide +kernel
  exact_mod_cast h i j

lemma signed_row (i : Fin 8) :
    10^14 * ∑ j, sign i * sign j * kernel i j < -76969108 := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => sign i * sign j * kernel i j)]
  simp only [Equiv.coe_addLeft,parity,kernel,add_sub_cancel_left]
  rw [Fin.sum_univ_eight]
  have a := alternating
  norm_num [sign,div_self (ne_of_gt a.1)]
  linarith only [a.2.2]

def form (M : Fin 8 → Fin 8 → ℝ) (v : Fin 8 → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * M i j

theorem negative : 10^14 * form kernel sign < -615752864 := by
  unfold form
  rw [mul_sum]
  have a := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => signed_row i)
  norm_num at a ⊢
  exact a

theorem stable (M : Fin 8 → Fin 8 → ℝ)
    (h : ∀ i j, |M i j - kernel i j| ≤ 9/10^8) : form M sign < 0 := by
  have b : form M sign - form kernel sign ≤ 64*(9/10^8) := by
    unfold form
    rw [← sum_sub_distrib]
    apply le_trans (b:=∑ _i : Fin 8, ∑ _j : Fin 8, (9/10^8:ℝ))
    · apply sum_le_sum
      intro i _
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      rw [← mul_sub]
      apply (le_abs_self _).trans
      simpa only [abs_mul,sign,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h i j
    norm_num
  linarith only [negative, b]

theorem rescale {J : Fin 8 → Fin 8 → ℝ} {p : ℝ} (hp : 0 < p)
    (h : ∀ i j, |J i j / p - kernel i j| ≤ 9/10^8)
    (w : Fin 8 → ℝ) (hw : ∀ i, 0 < w i) :
    form (fun i j => w i * w j * J i j) (fun i => sign i / w i) < 0 := by
  have eq : form (fun i j => w i * w j * J i j) (fun i => sign i / w i) =
      form (fun i j => J i j / p) sign * p := by
    unfold form
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have hi := hw i
    have hj := hw j
    field_simp
  rw [eq]
  exact mul_neg_of_neg_of_pos (stable _ h) hp

end
end Paper.ReflectionTest
