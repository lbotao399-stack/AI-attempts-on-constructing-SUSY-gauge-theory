import Paper.Orientation

/-! # The Gaussian of independent pairs has top coefficient of modulus one

Take the right derivatives in the reverse order of an oriented full word.
Their value agrees with integration up to its orientation. -/

namespace Paper.Berezin
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma reverse_word {l : List n} (h : l.Nodup) :
    derivs l (Paper.word l.reverse)=1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.nodup_cons] at h
    have hp : p ∉ l.reverse := by simpa using h.1
    have d := deriv_word hp (1 : Grass n)
    rw [one_mul,deriv_one,zero_mul,smul_zero] at d
    rw [List.reverse_cons,word_append,word_single]
    change derivs l (Paper.deriv p (Paper.word l.reverse*gen p))=1
    rw [deriv_gen,if_pos rfl,d,zero_mul,sub_zero,ih h.2]

theorem coefficient_norm {l : List n} (h : l.Nodup) (d : l.length=Fintype.card n)
    (X : Grass n) : ‖coefficient l X‖=‖berezinOn X‖ := by
  let f : Grass n →ₗ[ℂ] ℂ := body.toLinearMap ∘ₗ derivs l
  have scale (t : ℂ) (A) : f (subst (t • (1 : Matrix n n ℂ)) A)=
      det (t • (1 : Matrix n n ℂ))*f A := by
    have k := coefficient_diagonal (fun _ : n => t) l A
    rw [← smul_one_eq_diagonal,List.map_const',List.prod_replicate,d] at k
    rw [det_smul,det_one,mul_one]
    exact k
  have w := scale_constant (x:=weightOf f) fun t ht => weight_scaled (by
    rw [det_smul,det_one,mul_one]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)) (scale t)
  have c (A) : coefficient l A=body (weightOf f)*berezinOn A := by
    change f A=_
    rw [weightOf_spec f A]
    conv_lhs => rw [w,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
  have a := congrArg norm (c (Paper.word l.reverse))
  rw [coefficient,reverse_word h,map_one,norm_one,norm_mul,full_word
    (List.nodup_reverse.mpr h) (by rw [List.length_reverse,d]),mul_one] at a
  rw [c X,norm_mul,← a,one_mul]

omit [Fintype n] [DecidableEq n] in
private lemma doubled_list (l : List n) :
    (∀ p : n, (Sum.inl p : n ⊕ n) ∈ doubled l ↔ p ∈ l) ∧
    (∀ p : n, (Sum.inr p : n ⊕ n) ∈ doubled l ↔ p ∈ l) ∧
    (l.Nodup → (doubled l).Nodup) ∧ (doubled l).length=2*l.length := by
  induction l with
  | nil => simp [doubled]
  | cons p l ih =>
    obtain ⟨a,b,c,d⟩ := ih
    refine ⟨fun q => by simp [doubled,a],fun q => by simp [doubled,b],?_,?_⟩
    · intro h
      rw [List.nodup_cons] at h
      simp [doubled,a,b,c h.2,h.1]
    · simp only [doubled,List.length_cons,d]; omega

theorem hyperbolic_norm : ‖berezinOn (gaussianOn (hyperbolic (n:=n)))‖=1 := by
  let l := (Finset.univ : Finset n).toList
  have e : form (hyperbolic (n:=n))=(l.map couple).sum := by
    rw [show (l.map couple).sum=∑ p : n, couple p from Finset.sum_map_toList _ _]
    unfold form couple hyperbolic
    rw [Finset.smul_sum]
    simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply,zero_smul,Finset.sum_const_zero,zero_add,add_zero,
      Matrix.one_apply,Matrix.neg_apply,ite_smul,one_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [neg_smul,ite_smul,one_smul,zero_smul,Finset.sum_neg_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    rw [gen_swap (Sum.inr p) (Sum.inl p),neg_neg,← add_smul]
    norm_num
  have d := doubled_list l
  have h : l.Nodup := Finset.nodup_toList _
  have s : (doubled l).length=Fintype.card (n ⊕ n) := by
    rw [d.2.2.2,two_mul,Fintype.card_sum]
    simp [l]
  change ‖berezinOn (grassExp (form _))‖=1
  rw [e,← (factors_exp l).1,← coefficient_norm (d.2.2.1 h) s,coefficient,
    factors_top h,map_one,norm_one]

end
end Paper.Berezin
