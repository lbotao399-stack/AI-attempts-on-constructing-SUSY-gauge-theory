import Paper.Step04
import Paper.Step24

/-! # A local Ward identity with ordered insertions

A single row of the matrix gives a single contact. Summing the rows gives the trace
term, with a positive sign for the substitution in the observable. No matrix inversion
or division by the vacuum coefficient is used. -/

namespace Paper
open Matrix Complex
noncomputable section

namespace Berezin
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma permute (f : n → n → n → Grass n) :
    (∑ i, ∑ j, ∑ p, f i j p) = ∑ p, ∑ i, ∑ j, f i j p := by
  rw [Finset.sum_comm (f:=fun p i => ∑ j, f i j p)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The derivative of the quadratic exponent replaces each of its two slots. -/
lemma slope_pair (M A : Matrix n n ℂ) :
    (∑ p, slopeForm M p * subst A (gen p)) = form (Aᵀ*M+M*A) := by
  rw [form_add,add_comm]
  have h : form (Aᵀ*M) = (1/2 : ℂ) • ∑ p, ∑ i, ∑ j, -(M p i * A p j) • (gen i * gen j : Grass n) := by
    unfold form
    simp only [Matrix.mul_apply,transpose_apply,Finset.sum_smul]
    rw [permute]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gen_swap j i,smul_neg,neg_smul,mul_comm]
  rw [h,form]
  simp only [Matrix.mul_apply,Finset.sum_smul]
  rw [permute (fun i j p => (M i p * A p j) • (gen i * gen j : Grass n))]
  rw [← smul_add,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [slopeForm,subst_gen,smul_mul_assoc,Finset.sum_mul,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,sub_mul,sub_eq_add_neg,add_smul]

/-- One row of the infinitesimal change of variables. The term on the right is diagonal. -/
lemma contact_row (M : Matrix n n ℂ) (O : Grass n) (p q : n) :
    berezinOn (gaussianOn M * (deriv p O * gen q + O * (slopeForm M p * gen q))) =
      if p = q then berezinOn (gaussianOn M * O) else 0 := by
  have h := berezin_deriv p (O * gaussianOn M * gen q)
  rw [deriv_gen,passes_gaussian M p,deriv_gaussian,← gaussian_commute _ (deriv p O),
    ← mul_assoc O,← gaussian_commute _ O,add_mul,map_sub] at h
  have e := (sub_eq_zero.mp h).symm
  simp only [mul_add,← mul_assoc]
  rw [add_comm]
  by_cases h : p = q <;> simpa only [h,if_true,if_false,map_zero,← mul_assoc] using e

/-- Infinitesimal substitution in an arbitrary ordered insertion, including a site-dependent
matrix. The action variation and the Jacobian occur on the same side. -/
theorem contact (M A : Matrix n n ℂ) (O : Grass n) :
    berezinOn (gaussianOn M *
      ((∑ p, deriv p O * subst A (gen p)) + O * form (Aᵀ*M+M*A))) =
        trace A * berezinOn (gaussianOn M * O) := by
  rw [← slope_pair,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,map_sum,
    Matrix.trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [subst_gen,Finset.mul_sum,mul_smul_comm,← Finset.sum_add_distrib,← smul_add,
    map_sum,map_smul,smul_eq_mul,contact_row,Matrix.diag_apply,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

end Berezin

section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The right derivative and the odd replacement give two signs, so the
infinitesimal linear substitution obeys the ordinary Leibniz rule. -/
theorem replaced_mul (A : Matrix n n ℂ) (X Y : Grass n) :
    replaced A (X*Y) = X * replaced A Y + replaced A X * Y := by
  have swap (p : n) : subst (-1 : Matrix n n ℂ) Y * gen p = gen p * Y := by
    rw [swap_involute,subst_comp,neg_mul_neg,Matrix.one_mul,subst_one]
  unfold replaced
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [deriv_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
  congr 2
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by rw [mul_smul_comm,smul_mul_assoc,swap]

/-- One contact per position of the ordered word, including repeated generators. -/
theorem replaced_word (A : Matrix n n ℂ) (l : List n) :
    replaced A (word l) =
      ∑ i : Fin l.length, word (l.take i.val) * subst A (gen (l.get i)) *
        word (l.drop (i.val+1)) := by
  have cons (p : n) (r : List n) : word (p::r) = gen p * word r := by simp [word]
  induction l with
  | nil => simp [replaced,word,deriv_one]
  | cons p l ih =>
    rw [cons,replaced_mul,ih,add_comm,replaced_gen,← subst_gen,Finset.mul_sum]
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.val_zero,List.take_zero,
      List.get_cons_zero,Fin.val_succ,List.drop_succ_cons,List.take_succ_cons,cons]
    simp only [word,List.map_nil,List.prod_nil,one_mul,List.drop_zero,mul_assoc]
    rfl

end

variable {N : ℕ+}

/-- The local identity on the actual gluino. Only replacements at the given site survive.
The action variation is retained, even at zero modes. -/
theorem site_contact (cut : Lattice N) (U : GaugeField N) (x : Lattice N) (O : Grassmann N) :
    let M := onSpin chargeConj * overlap cut U
    let A := chiralGenerator cut U
    let R : FieldOp N := of fun p q => if p.1 = x then A p q else 0
    berezin (gaussian M *
      ((∑ p, if p.1 = x then deriv p O * subst A (gen p) else 0) + O * form (Rᵀ*M+M*R))) =
        (∑ p, if p.1 = x then A p p else 0) * berezin (gaussian M * O) := by
  intro M A R
  have h : (∑ p, if p.1 = x then deriv p O * subst A (gen p) else 0) =
      ∑ p, deriv p O * subst R (gen p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases e : p.1 = x <;> simp [subst_gen,R,e]
  rw [h]
  exact Berezin.contact M R O

end
end Paper
