import Paper.Pfaffian
open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace U08Rect
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
lemma rect_pairs (A : Matrix n n ℂ) (B : Matrix n (ι × Bool) ℂ) (s : Perm (ι × Bool)) :
    ∏ i, (Bᵀ*A*B) (s (i,false)) (s (i,true)) =
      ∑ f : ι × Bool → n, (∏ p, B (f p) (s p))*∏ i, A (f (i,false)) (f (i,true)) := by
  have h : ∀ i, (Bᵀ*A*B) (s (i,false)) (s (i,true)) =
      ∑ g : Bool → n, (∏ b, B (g b) (s (i,b)))*A (g false) (g true) := by
    intro i
    rw [← (Equiv.boolArrowEquivProd n).symm.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Matrix.transpose_apply]; ring
  simp_rw [h]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ,← (Equiv.curry ι Bool n).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_prod_type]; rfl
omit [DecidableEq n] in
theorem rect_pf (A : Matrix n n ℂ) (B : Matrix n (ι × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (ι × Bool)) (Bᵀ*A*B) =
      ∑ f : ι × Bool → n, det (of fun p q => B (f p) q) * ∏ i, A (f (i,false)) (f (i,true)) := by
  have key : ∀ f : ι × Bool → n, ∑ s : Perm (ι × Bool), ((Perm.sign s : ℤ):ℂ)*∏ p, B (f p) (s p)=
      det (of fun p q => B (f p) q) := by
    intro f; rw [← Matrix.det_transpose,Matrix.det_apply']; rfl
  unfold Paper.pfaffian
  simp only [Equiv.refl_apply]
  simp_rw [rect_pairs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← key,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def weightedPair (w : κ → ℂ) : Matrix (κ × Bool) (κ × Bool) ℂ :=
  fun p q => if p.1 = q.1 then (if p.2 = q.2 then 0 else if q.2 then w p.1 else -w p.1) else 0

noncomputable def validChoices : Finset (ι × Bool → κ × Bool) := by
  classical
  exact Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, (f (i,false)).1 = (f (i,true)).1

theorem rect_weighted_pair (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (ι × Bool)) (Bᵀ*weightedPair w*B) =
      (validChoices (ι := ι) (κ := κ)).sum (fun f =>
        det (of fun p q => B (f p) q) * ∏ i, weightedPair w (f (i,false)) (f (i,true))) := by
  classical
  rw [rect_pf]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ hf
  have hbad : ¬(Function.Injective f ∧ ∀ i, (f (i,false)).1 = (f (i,true)).1) := by
    simpa [validChoices] using hf
  by_cases h : Function.Injective f
  · have h' : ¬ ∀ i, (f (i,false)).1 = (f (i,true)).1 := fun h' => hbad ⟨h,h'⟩
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [weightedPair,hi]),mul_zero]
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨p,q,hpq,hn⟩ := h
    rw [Matrix.det_zero_of_row_eq hn (by funext r; simp [hpq]),zero_mul]
theorem valid_term (w : κ → ℂ) (B : Matrix (κ × Bool) (ι × Bool) ℂ)
    (f : ι × Bool → κ × Bool) (hf : f ∈ validChoices (ι := ι) (κ := κ)) :
    det (of fun p q => B (f p) q) * ∏ i, weightedPair w (f (i,false)) (f (i,true)) =
      det (of fun p q : ι × Bool => B ((f (p.1,false)).1,p.2) q) *
        ∏ i, w (f (i,false)).1 := by
  classical
  have h : Function.Injective f ∧ ∀ i, (f (i,false)).1 = (f (i,true)).1 := by
    simpa [validChoices] using hf
  let φ : ι → Perm Bool := fun i => if (f (i,false)).2 then Equiv.swap false true else 1
  have same : ∀ i b, f (i,b) = ((f (i,false)).1, φ i b) := by
    intro i b
    have different : (f (i,false)).2 ≠ (f (i,true)).2 := by
      intro hh
      have := h.1 (Prod.ext (h.2 i) hh)
      exact Bool.false_ne_true (congrArg Prod.snd this)
    cases b
    · refine Prod.ext ?_ ?_
      · rfl
      · dsimp [φ]
        cases (f (i,false)).2 <;> simp
    · refine Prod.ext ?_ ?_
      · exact (h.2 i).symm
      · dsimp [φ]
        cases h0 : (f (i,false)).2 <;> cases h1 : (f (i,true)).2 <;> simp_all
  let s : Perm (ι × Bool) := Equiv.prodCongrRight φ
  let R : Matrix (ι × Bool) (ι × Bool) ℂ :=
    of fun p q => B ((f (p.1,false)).1,p.2) q
  have hd : det (of fun p q => B (f p) q) = ((Perm.sign s : ℤ):ℂ) * det R := by
    rw [← Matrix.det_permute s R]
    congr 1
    ext ⟨i,b⟩ q
    change B (f (i,b)) q = B ((f (i,false)).1,φ i b) q
    rw [same]
  have ht : ((Perm.sign s : ℤ):ℂ) * ∏ i, weightedPair w (f (i,false)) (f (i,true)) =
      ∏ i, w (f (i,false)).1 := by
    rw [show Perm.sign s = ∏ i, Perm.sign (φ i) by exact Perm.sign_prodCongrRight φ]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have ne : (f (i,false)).2 ≠ (f (i,true)).2 := by
      intro hh
      exact Bool.false_ne_true (congrArg Prod.snd (h.1 (Prod.ext (h.2 i) hh)))
    dsimp [φ]
    unfold weightedPair
    rw [if_pos (h.2 i),if_neg ne]
    cases h0 : (f (i,false)).2 <;> simp
    · have h1 : (f (i,true)).2 = true := by
        cases hx : (f (i,true)).2
        · exact False.elim (ne (h0.trans hx.symm))
        · rfl
      simp [h1]
    · have h1 : (f (i,true)).2 = false := by
        cases hx : (f (i,true)).2
        · rfl
        · exact False.elim (ne (h0.trans hx.symm))
      simp [h1]
  rw [hd]
  calc
    _ = det R * (((Perm.sign s : ℤ):ℂ) * ∏ i, weightedPair w (f (i,false)) (f (i,true))) := by ring
    _ = _ := by rw [ht]
def weightDiag (w : κ → ℂ) : Matrix (κ × Bool) (κ × Bool) ℂ :=
  diagonal fun p => if p.2 then 1 else w p.1

theorem weighted_pair_congr (w : κ → ℂ) :
    weightedPair w = (weightDiag w)ᵀ * Paper.pairing (Equiv.refl (κ × Bool)) * weightDiag w := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [weightDiag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if i = j then (if b = c then 0 else if c then w i else -w i) else 0) = _
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp [Paper.pairing]
  · simp [Paper.pairing,h]

theorem weighted_square (w : κ → ℂ) (B : Matrix (κ × Bool) (κ × Bool) ℂ) :
    Paper.pfaffian (Equiv.refl (κ × Bool)) (Bᵀ * weightedPair w * B) =
      det B * (∏ i, w i) * Paper.pfaffian (Equiv.refl (κ × Bool)) (Paper.pairing (Equiv.refl (κ × Bool))) := by
  rw [Paper.pfaffian_congr,weighted_pair_congr,Paper.pfaffian_congr]
  have d : det (weightDiag w) = ∏ i, w i := by
    rw [weightDiag,Matrix.det_diagonal,Fintype.prod_prod_type]
    simp
  rw [d]
  ring
#print axioms U08Rect.weighted_square
#print axioms U08Rect.weighted_pair_congr
#print axioms U08Rect.valid_term
#print axioms U08Rect.rect_weighted_pair
#print axioms U08Rect.rect_pairs
#print axioms U08Rect.rect_pf
end U08Rect
