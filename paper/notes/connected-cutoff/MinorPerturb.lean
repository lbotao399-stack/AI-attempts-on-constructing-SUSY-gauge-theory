import MinorColumn

/-! # A Gaussian perturbation of ordered gluino words

Each insertion of the quadratic form consumes two generator bounds.
The constant term cancels before the triangle inequality is applied.
-/

namespace Paper.Occupied
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] {r C : ℝ}

def insertionCost (r : ℝ) (E : Matrix n n ℂ) : ℝ :=
  (1/2 : ℝ) * (∑ i, ∑ j, ‖E i j‖) * r^2

omit [DecidableEq n] in
theorem insertionCost_nonneg (r : ℝ) (E : Matrix n n ℂ) :
    0 ≤ insertionCost r E := by
  unfold insertionCost
  positivity

variable (f : Grass n →ₗ[ℂ] ℂ) (hf : ∀ w : List n, ‖f (word w)‖ ≤ r^w.length * C)

include hf in
theorem form_word_bound (E : Matrix n n ℂ) (w : List n) :
    ‖f (form E * word w)‖ ≤ r^w.length * (insertionCost r E * C) := by
  have hp (i j : n) : ‖f (gen i * gen j * word w)‖ ≤ r^(w.length+2) * C := by
    rw [mul_assoc]
    exact hf (i :: j :: w)
  simp only [form,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  refine le_trans (b := 1/2 * ((∑ i, ∑ j, ‖E i j‖) * (r^(w.length+2) * C)))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (le_of_eq ?_)
  · simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hp i j) (norm_nonneg _)
  · rw [insertionCost,pow_add]
    ring

include hf in
theorem form_pow_word_bound (E : Matrix n n ℂ) (k : ℕ) (w : List n) :
    ‖f (form E ^ k * word w)‖ ≤ r^w.length * (insertionCost r E ^ k * C) := by
  induction k generalizing w with
  | zero => simpa using hf w
  | succ k ih =>
    let g := f ∘ₗ LinearMap.mulLeft ℂ (form E ^ k)
    have hg : ∀ u, ‖g (word u)‖ ≤ r^u.length * (insertionCost r E ^ k * C) := ih
    rw [pow_succ,mul_assoc]
    exact (form_word_bound g hg E w).trans_eq (by rw [pow_succ']; ring)

/-- The tail starts at one, including when the index type is empty. -/
private theorem exp_tail_le {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (∑ k ∈ Finset.range d, x^(k+1) / ((k+1).factorial : ℝ)) ≤ Real.exp x - 1 := by
  have h := Real.sum_le_exp_of_nonneg hx (d+1)
  rw [Finset.sum_range_succ',pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
  exact le_sub_iff_add_le.mpr h

include hf in
theorem gaussian_perturb_word_bound (hr : 0 ≤ r) (hC : 0 ≤ C)
    (E : Matrix n n ℂ) (w : List n) :
    ‖f ((gaussianOn E - 1) * word w)‖ ≤
      r^w.length * ((Real.exp (insertionCost r E) - 1) * C) := by
  rw [gaussianOn,Finset.sum_range_succ',Nat.factorial_zero,Nat.cast_one,
    inv_one,pow_zero,one_smul,add_sub_cancel_right]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_tail_le (insertionCost_nonneg r E) (Fintype.card n)) hC) (pow_nonneg hr _))
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (form_pow_word_bound f hf E (k+1) w)
    (by positivity)).trans_eq (by ring)

end
end Paper.Occupied
