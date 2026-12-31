import ChargeLimit.MinorVacuum

/-! An ordered insertion of two generators can be exponentiated
at the cost of a rank-two skew matrix. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]

def spike (p q : n) (z : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = p then if j = q then z else 0 else 0

def twin (p q : n) : Matrix n n ℂ := spike p q 1 + spike q p (-1)

omit [Fintype n] in
lemma twin_alt (p q : n) : (twin p q)ᵀ = -twin p q := by
  ext i j : 1
  simp only [twin,transpose_apply,spike,Matrix.of_apply,Matrix.add_apply,Matrix.neg_apply]
  split_ifs <;> ring

lemma spike_form (p q : n) (z : ℂ) :
    form (spike p q z) = (1/2:ℂ) • z • (gen p * gen q) := by
  unfold form
  rw [Finset.sum_eq_single p]
  · simp [spike,ite_smul]
  · intro i _ hi
    simp [spike,hi]
  exact fun h => (h (Finset.mem_univ _)).elim

lemma twin_form (p q : n) : form (twin p q) = gen p * gen q := by
  rw [twin,form_add,spike_form,spike_form,gen_swap q p,neg_smul,one_smul,one_smul,
    neg_neg,← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]

lemma twin_exp (p q : n) : gaussianOn (twin p q) = 1 + gen p * gen q := by
  let x := (gen p : Grass n) * gen q
  have he : x*x = 0 := by
    unfold x
    rw [mul_assoc,← mul_assoc (gen q),gen_swap q p,neg_mul,mul_neg,
      mul_assoc,gen_sq,mul_zero,mul_zero,neg_zero]
  have h0 : body x = 0 := by unfold x; rw [← twin_form,form_body]
  change grassExp (form (twin p q)) = 1 + x
  rw [show form (twin p q) = x from twin_form _ _,
    ← exp_extend h0 (K:=Fintype.card n+2) (by omega),Finset.sum_range_succ',
    Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun k _ => by
    rw [pow_succ,pow_succ,mul_assoc,he,mul_zero,smul_zero]]
  simp [add_comm]

lemma grow (A : Matrix n n ℂ) (p q : n) :
    gaussianOn (A + twin p q) = gaussianOn A * (1 + gen p * gen q) := by
  rw [← twin_exp]
  change grassExp (form (A + twin p q)) = _
  rw [form_add]
  exact exp_add (form_even _) (form_even _) (form_body _) (form_body _)

end ChargeLimit.Minor
