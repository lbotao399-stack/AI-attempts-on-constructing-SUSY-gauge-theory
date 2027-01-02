import ReferenceFineWick
set_option autoImplicit false
noncomputable section
namespace Paper.ReferenceFinePolynomial
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Fock.NativeReferenceBra
open Paper.ReferenceFineWick
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open CliffordAlgebra Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable {p : ℕ} (plus : Fin p→Bool)
abbrev I (p : ℕ) := PairSlot p
abbrev Term (p : ℕ) := ℂ × List (I p)
abbrev Polynomial (p : ℕ) := List (Term p)

def weight (P : Polynomial p) : ℝ := (P.map (fun t=>‖t.1‖)).sum
def ext (P : Polynomial p) : PFock p := (P.map (fun t=> t.1 • exWord t.2)).sum

/-- One right contraction through a forward word. Each deletion has
its original CAR sign (length of the tail); repeated labels are
kept as separate terms and cancel algebraically where necessary. -/
def contractWord (i : I p) : List (I p)→Polynomial p
  | []=>[]
  | j::w => (((-1:ℂ)^w.length)*contactB plus (basisVec i) (basisVec j),w)::
    (contractWord i w).map (fun t=>(t.1,j::t.2))

def appendTerm (i : I p) (t : Term p) : Polynomial p :=
  (t.1,t.2++[i])::(contractWord plus i t.2).map (fun q=>(-t.1*q.1,q.2))

def appendStep (i : I p) (P : Polynomial p) : Polynomial p := P.flatMap (appendTerm plus i)

/-- Input list is reversed for structural recursion; output polynomial
always has the *forward* physical operator order. -/
def normalizeRev : List (I p)→Polynomial p
  | []=>[(1,[])]
  | i::w=>appendStep plus i (normalizeRev w)
def normalizeWord (w : List (I p)) : Polynomial p := normalizeRev plus w.reverse

lemma contract_count (i : I p) (w : List (I p)) : (contractWord plus i w).length=w.length := by
  induction w with
  | nil=>rfl
  | cons j w ih=>simp [contractWord,ih]

lemma contact_norm (i j : I p) : ‖contactB plus (basisVec i) (basisVec j)‖≤1 := by
  rw [contact_coordinate plus]
  split_ifs
  · rcases i with ⟨a,b⟩;fin_cases b <;> cases h:plus a <;> simp [chirSign,pairSign,h]
  · simp

lemma contract_coeff (i : I p) (w : List (I p)) (t : Term p)
    (ht : t∈contractWord plus i w) : ‖t.1‖≤1 := by
  induction w generalizing t with
  | nil=>simp [contractWord] at ht
  | cons j w ih=>
    rcases List.mem_cons.mp ht with rfl|ht
    · simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact contact_norm plus i j
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact ih q hq

lemma contract_delete (i : I p) (w : List (I p)) (t : Term p)
    (ht : t∈contractWord plus i w) : t.2.Sublist w ∧ t.2.length+1=w.length := by
  induction w generalizing t with
  | nil=>simp [contractWord] at ht
  | cons j w ih=>
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨List.Sublist.cons _ (List.Sublist.refl _),rfl⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hs,hl⟩:=ih q hq
      exact ⟨List.Sublist.cons₂ _ hs,by simp [hl]⟩

lemma contract_weight (i : I p) (w : List (I p)) :
    weight (contractWord plus i w)≤w.length := by
  unfold weight
  calc
    _ ≤ ((contractWord plus i w).map (fun _=>(1:ℝ))).sum := by
      apply List.sum_le_sum
      intro t ht
      exact contract_coeff plus i w t ht
    _ = _ := by simp [contract_count]

lemma append_weight (i : I p) (t : Term p) :
    weight (appendTerm plus i t) ≤ (t.2.length+1:ℝ)*‖t.1‖ := by
  unfold appendTerm weight
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,norm_mul,norm_neg]
  have he : ((contractWord plus i t.2).map (fun q=>‖t.1‖*‖q.1‖)).sum =
      ‖t.1‖*weight (contractWord plus i t.2) := by
    unfold weight
    induction contractWord plus i t.2 with
    | nil=>simp
    | cons q l ih=>simp [ih,mul_add]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (contract_weight plus i t.2) (norm_nonneg t.1)]

/-- Weighted norm of one append step, with no Gaussian singularity or
coefficient multiplicity hidden in a ratio. -/
lemma step_weight (i : I p) (P : Polynomial p) (d : ℕ)
    (hP : ∀ t∈P,t.2.length≤d) :
    weight (appendStep plus i P) ≤ (d+1:ℝ)*weight P := by
  induction P with
  | nil=>simp [weight,appendStep]
  | cons t P ih=>
    have h := hP t List.mem_cons_self
    have hh := ih (fun q hq=>hP q (List.mem_cons_of_mem _ hq))
    have ht := (append_weight plus i t).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h) (norm_nonneg _))
    simp only [appendStep,List.flatMap_cons,weight,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,mul_add] at *
    exact add_le_add ht hh

/-- Every output word is a sublist of the original forward word.
Appending a raw generator increases length by one, or a contact
deletes one prior row and the new row, retaining the parity. -/
lemma normal_word_support (w : List (I p)) (t : Term p) (ht : t∈normalizeRev plus w) :
    t.2.Sublist w.reverse ∧ t.2.length%2=w.length%2 := by
  induction w generalizing t with
  | nil=>simpa [normalizeRev] using ht
  | cons i w ih=>
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    obtain ⟨hs,hpar⟩:=ih q hq
    rcases List.mem_cons.mp ht with rfl|ht
    · refine ⟨?_,?_⟩
      · rw [List.reverse_cons]; exact hs.append (List.Sublist.refl [i])
      · simp; omega
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      obtain ⟨hs',hl⟩:=contract_delete plus i q.2 u hu
      refine ⟨(hs'.trans hs).trans (List.sublist_append_left _ _),?_⟩
      simp; omega

/-- The factorial bound counts every uncontracted/contact term,
without assuming sites or components distinct. -/
theorem normal_word_weight (w : List (I p)) : weight (normalizeRev plus w)≤w.length.factorial := by
  induction w with
  | nil=>simp [normalizeRev,weight]
  | cons i w ih=>
    have h := step_weight plus i (normalizeRev plus w) w.length
      (fun t ht=>by have := (normal_word_support plus w t ht).1.length_le; simpa using this)
    calc
      _ ≤ (w.length+1:ℝ)*weight (normalizeRev plus w) := h
      _ ≤ (w.length+1:ℝ)*(w.length.factorial:ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by simp [Nat.factorial_succ]

end Paper.ReferenceFinePolynomial

namespace Paper.ReferenceFinePolynomial
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Fock.NativeReferenceBra
open Paper.ReferenceFineWick
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open CliffordAlgebra Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable {p : ℕ} (plus : Fin p→Bool)

lemma exWord_append (w v : List (I p)) : exWord (w++v)=exWord w*exWord v := by
  simp [exWord,List.prod_append]

lemma ext_add (P Q : Polynomial p) : ext (P++Q)=ext P+ext Q := by simp [ext]
lemma ext_prefix (j : I p) (P : Polynomial p) :
    ext (P.map (fun t=>(t.1,j::t.2)))=ExteriorAlgebra.ι ℂ (basisVec j)*ext P := by
  induction P with
  | nil=>simp [ext]
  | cons t P ih=>
    change t.1 • (ExteriorAlgebra.ι ℂ (basisVec j)*exWord t.2)+_ = _
    rw [ih,mul_add,mul_smul_comm]; rfl
lemma ext_suffix (j : I p) (P : Polynomial p) :
    ext (P.map (fun t=>(t.1,t.2++[j])))=ext P*ExteriorAlgebra.ι ℂ (basisVec j) := by
  induction P with
  | nil=>simp [ext]
  | cons t P ih=>
    change t.1 • exWord (t.2++[j])+_ = _
    rw [ih,exWord_append,add_mul,smul_mul_assoc]
    rfl
lemma ext_scale (c : ℂ) (P : Polynomial p) :
    ext (P.map (fun t=>(c*t.1,t.2)))=c • ext P := by
  induction P with
  | nil=>simp [ext]
  | cons t P ih=>simp [ext,ih,smul_smul,smul_add]

/-- Right contraction recurrence at the LAST letter. This is exactly
Mathlib.contractRight_mul_ι, but verified first on the explicit
coefficient polynomial to establish contact counting. -/
lemma contract_append (i j : I p) (w : List (I p)) :
    ext (contractWord plus i (w++[j])) =
      contactB plus (basisVec i) (basisVec j) • exWord w -
        ext (contractWord plus i w)*ExteriorAlgebra.ι ℂ (basisVec j) := by
  induction w with
  | nil=>simp [contractWord,ext,exWord]
  | cons a w ih=>
    simp only [List.cons_append,contractWord,ext,List.map_cons,List.sum_cons,List.length_append,
      List.length_singleton,pow_succ]
    change (((-1:ℂ)^w.length*(-1))*contactB plus (basisVec i) (basisVec a)) • exWord (w++[j]) +
      ext ((contractWord plus i (w++[j])).map (fun t=>(t.1,a::t.2))) =
      contactB plus (basisVec i) (basisVec j) • (ExteriorAlgebra.ι ℂ (basisVec a)*exWord w)-
      ((((-1:ℂ)^w.length)*contactB plus (basisVec i) (basisVec a)) • exWord w +
        ext ((contractWord plus i w).map (fun t=>(t.1,a::t.2)))) * ExteriorAlgebra.ι ℂ (basisVec j)
    rw [ext_prefix,ext_prefix,ih,exWord_append]
    simp only [exWord,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,
      ←mul_assoc,mul_sub,add_mul,mul_smul_comm,smul_mul_assoc,mul_neg_one,neg_mul,neg_smul]
    abel

lemma contract_exact (i : I p) (w : List (I p)) :
    ext (contractWord plus i w) = contractRight (exWord w) (contactB plus (basisVec i)) := by
  induction w using List.reverseRecOn with
  | nil=>simp [contractWord,ext,exWord,contractRight_eq]
  | append_singleton w j ih=>
    rw [contract_append plus i j w,exWord_append,show exWord [j]=ExteriorAlgebra.ι ℂ (basisVec j) by simp [exWord],
      contractRight_mul_ι,ih]

lemma append_exact (i : I p) (P : Polynomial p) :
    ext (appendStep plus i P) = ext P*ExteriorAlgebra.ι ℂ (basisVec i)-
      contractRight (ext P) (contactB plus (basisVec i)) := by
  induction P with
  | nil=>simp [ext,appendStep,contractRight_eq]
  | cons t P ih=>
    rw [appendStep,List.flatMap_cons,ext_add]
    have he : ext (appendTerm plus i t) = t.1 • (exWord t.2*ExteriorAlgebra.ι ℂ (basisVec i)-
      contractRight (exWord t.2) (contactB plus (basisVec i))) := by
      unfold appendTerm
      change t.1 • exWord (t.2++[i]) + ext ((contractWord plus i t.2).map (fun q=>(-t.1*q.1,q.2))) = _
      rw [ext_scale,contract_exact plus i t.2,exWord_append,show exWord [i]=ExteriorAlgebra.ι ℂ (basisVec i) by simp [exWord],
        ←neg_smul,smul_sub,sub_eq_add_neg]
    rw [he,ih]
    change _ = (t.1 • exWord t.2+ext P)*_ - contractRight (t.1 • exWord t.2+ext P) _
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,add_mul,smul_mul_assoc,smul_sub]
    abel

lemma normal_append (i : I p) (F : PFock p) :
    normal plus (F*ExteriorAlgebra.ι ℂ (basisVec i)) =
      normal plus F*ExteriorAlgebra.ι ℂ (basisVec i)-
      contractRight (normal plus F) (contactB plus (basisVec i)) := by
  unfold normal
  rw [reverse.map_mul,reverse_ι,changeForm_ι_mul,map_sub,reverse.map_mul,reverse_ι,
    contractRight_eq,reverse_reverse]

/-- The actual historical Wick map equals this explicit local finite
polynomial, with no unverified replacement of central contractions. -/
theorem normal_exact (w : List (I p)) :
    ext (normalizeRev plus w)=normal plus (exWord w.reverse) := by
  induction w with
  | nil=>simp [normalizeRev,ext,normal,exWord,changeForm_one]
  | cons i w ih=>
    rw [normalizeRev,append_exact,ih,List.reverse_cons,exWord_append,
      show exWord [i]=ExteriorAlgebra.ι ℂ (basisVec i) by simp [exWord], normal_append]

end Paper.ReferenceFinePolynomial

namespace Paper.ReferenceFinePolynomial
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Fock.NativeReferenceBra
open Paper.ReferenceFineWick
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable {p : ℕ} (plus : Fin p→Bool)

/-- Exact operator norm bound for each allowed CAR letter. This uses
native C*-operator norm and CAR, NOT a Frobenius dimension bound. -/
lemma put_norm_le {n : Type*} [Fintype n] [LinearOrder n] (i : n) : ‖put i‖≤1 := by
  have hCAR := mixed i i
  rw [if_pos rfl] at hCAR
  have hle : star (put i)*put i ≤ 1 := by
    rw [←hCAR]
    exact le_add_of_nonneg_right (mul_star_self_nonneg _)
  have hn : ‖star (put i)*put i‖≤1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr hle
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg (put i)]

lemma good_norm (i : I p) : ‖good plus i‖≤1 := by
  unfold good; split_ifs
  · rw [norm_smul]
    have h : ‖pairSign i.2‖=1 := by rcases i with ⟨a,b⟩; fin_cases b <;> simp [pairSign]
    rw [h,one_mul]; exact put_norm_le _
  · rw [norm_star]; exact put_norm_le _

lemma good_word_norm (w : List (I p)) : ‖goodAlg plus (exWord w)‖≤1 := by
  induction w with
  | nil=>simp [exWord]
  | cons i w ih=>
    change ‖goodAlg plus (ExteriorAlgebra.ι ℂ (basisVec i)*exWord w)‖≤1
    rw [map_mul,show goodAlg plus (ExteriorAlgebra.ι ℂ (basisVec i))=good plus i by
      unfold goodAlg; rw [ExteriorAlgebra.lift_ι_apply]; exact goodCoord plus i]
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul (good_norm plus i) ih (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)))

lemma poly_operator_bound (P : Polynomial p) : ‖goodAlg plus (ext P)‖≤weight P := by
  induction P with
  | nil=>simp [ext,weight]
  | cons t P ih=>
    change ‖goodAlg plus (t.1 • exWord t.2+ext P)‖≤‖t.1‖+weight P
    rw [map_add,map_smul]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (good_word_norm plus _)) ih)

/-- Exact all-order native Fine stencil with uniform operator norm
on any finite period, in the original paired field coordinates. -/
theorem normal_fine_bound (T : Finset (I p)) (w : List (I p))
    (h : ∀ i∈w,i∈T∧partner i∈T) :
    Fine (plusSet plus) T (decide (w.length%2=1)) (goodAlg plus (normal plus (exWord w))) ∧
      ‖goodAlg plus (normal plus (exWord w))‖ ≤ w.length.factorial := by
  let P := normalizeRev plus w.reverse
  have he := normal_exact plus w.reverse
  rw [List.reverse_reverse] at he
  change ext P=normal plus (exWord w) at he
  rw [←he]
  refine ⟨?_,(poly_operator_bound plus P).trans (by simpa [P] using normal_word_weight plus w.reverse)⟩
  have hf : ∀ t∈P,Fine (plusSet plus) T (decide (w.length%2=1))
      (t.1 • goodAlg plus (exWord t.2)) := by
    intro t ht
    have ⟨hs,hpar⟩:=normal_word_support plus w.reverse t ht
    rw [List.reverse_reverse] at hs
    rw [List.length_reverse] at hpar
    rw [←hpar]
    exact (good_word_fine plus T t.2 (fun i hi=>h i (hs.subset hi))).scale _
  unfold ext
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_def,map_smul]
  induction P with
  | nil=>exact Fine.empty _
  | cons t P ih=>
    exact (hf t List.mem_cons_self).add (ih (fun t ht=>hf t (List.mem_cons_of_mem _ ht)))

end Paper.ReferenceFinePolynomial
